use anyhow::{Context as _, Ok, Result};
use cosmic_text::{
    Attrs, AttrsList, Ellipsize, Fallback as _, Family, Font as CosmicTextFont,
    FontFeatures as CosmicFontFeatures, FontSystem, ShapeBuffer, ShapeLine, Stretch, Style, Weight,
    fallback::{FontFallbackIter, PlatformFallback},
    skrifa::{
        MetadataProvider as _, Tag as SkrifaTag,
        raw::{
            FontRead as _, FontRef, TableProvider as _,
            tables::cmap::{CmapSubtable, PlatformId},
        },
    },
};
use gpui::{
    Bounds, ColorBitmapSupport, ColorGlyphSupport, ColrSupport, DevicePixels, FallbackFontClass,
    Font, FontData, FontFaceInfo, FontFallbacks, FontFeatures, FontId, FontMetrics, FontRun,
    GenericFontFamily, GlyphId, IsZero as _, LineLayout, MissingGlyph, MissingGlyphSink, Pixels,
    PlatformTextSystem, RenderGlyphParams, SUBPIXEL_VARIANTS_X, SUBPIXEL_VARIANTS_Y, ShapedGlyph,
    ShapedRun, SharedString, Size, TextRenderingMode, point, size, swap_rgba_pa_to_bgra,
};

use gpui_util::{
    ResultExt as _,
    collections::{FxHashMap, FxHashSet},
};
use itertools::Itertools;
use parking_lot::RwLock;
use smallvec::SmallVec;
use std::{borrow::Cow, iter::Peekable, ops::Range, sync::Arc};
use swash::{
    scale::{Render, ScaleContext, Source, StrikeWith},
    zeno::{Format, Vector},
};
use unicode_properties::{EmojiStatus, UnicodeEmoji as _};
use unicode_script::{Script, UnicodeScript as _};
use unicode_segmentation::UnicodeSegmentation;

/// How much text is shaped before words unused since the last trim leave the shaped word cache.
const SHAPED_TEXT_BEFORE_TRIM: usize = 32 * 1024;

pub struct CosmicTextSystem(RwLock<CosmicTextSystemState>);

/// The desktop's preferred antialiasing, which [`TextRenderingMode::PlatformDefault`] resolves to.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum SystemTextRenderingMode {
    /// Subpixel antialiasing for a horizontal RGB panel.
    #[default]
    Subpixel,
    /// Grayscale antialiasing.
    Grayscale,
}

impl From<SystemTextRenderingMode> for TextRenderingMode {
    fn from(mode: SystemTextRenderingMode) -> Self {
        match mode {
            SystemTextRenderingMode::Subpixel => Self::Subpixel,
            SystemTextRenderingMode::Grayscale => Self::Grayscale,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct FontKey {
    family: SharedString,
    features: FontFeatures,
    fallbacks: Option<FontFallbacks>,
}

impl FontKey {
    fn new(family: SharedString, features: FontFeatures, fallbacks: Option<FontFallbacks>) -> Self {
        Self {
            family,
            features,
            fallbacks,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct LoadedFontKey {
    database_id: cosmic_text::fontdb::ID,
    font: FontKey,
    /// The weight a variable face is drawn at; a face's own weight otherwise.
    weight: u16,
    /// The weight the font was requested at, which its fallback faces follow.
    requested_weight: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct SystemFallbackProbeKey {
    character: char,
    script: Option<Script>,
    weight: u16,
    style: Style,
    stretch: Stretch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SystemFallbackOutcome {
    Promoted,
    Covered,
    Uncovered,
}

enum ExcludedFace {
    File(std::path::PathBuf, u32),
    Binary(usize, u32),
}

impl ExcludedFace {
    fn from_face(face: &cosmic_text::fontdb::FaceInfo) -> Self {
        match &face.source {
            cosmic_text::fontdb::Source::File(path)
            | cosmic_text::fontdb::Source::SharedFile(path, _) => {
                Self::File(path.clone(), face.index)
            }
            cosmic_text::fontdb::Source::Binary(data) => {
                Self::Binary(Arc::as_ptr(data) as *const () as usize, face.index)
            }
        }
    }

    fn matches(&self, face: &cosmic_text::fontdb::FaceInfo) -> bool {
        match (self, &face.source) {
            (
                Self::File(path, index),
                cosmic_text::fontdb::Source::File(other)
                | cosmic_text::fontdb::Source::SharedFile(other, _),
            ) => *index == face.index && path == other,
            (Self::Binary(ptr, index), cosmic_text::fontdb::Source::Binary(data)) => {
                *index == face.index && *ptr == Arc::as_ptr(data) as *const () as usize
            }
            _ => false,
        }
    }
}

enum SystemFontFamily {
    Named(String),
    #[cfg(all(feature = "fontconfig", target_os = "linux", not(target_env = "ohos")))]
    Fontconfig(std::sync::OnceLock<String>),
}

impl From<&str> for SystemFontFamily {
    fn from(name: &str) -> Self {
        Self::Named(name.to_owned())
    }
}

impl SystemFontFamily {
    fn name(&self, _system_db: &cosmic_text::fontdb::Database) -> &str {
        match self {
            Self::Named(name) => name,
            #[cfg(all(feature = "fontconfig", target_os = "linux", not(target_env = "ohos")))]
            Self::Fontconfig(name) => name.get_or_init(|| {
                font_kit::source::SystemSource::new()
                    .select_family_by_name("sans-serif")
                    .ok()
                    .and_then(|handles| handles.fonts().first()?.load().ok())
                    .map(|face| face.family_name())
                    .filter(|name| {
                        _system_db
                            .faces()
                            .any(|face| face.families.iter().any(|(family, _)| family == name))
                    })
                    .unwrap_or_else(|| "IBM Plex Sans".into())
            }),
        }
    }
}

struct CosmicTextSystemState {
    system_rendering_mode: SystemTextRenderingMode,
    font_system: FontSystem,
    /// System font catalog scanned at startup without keeping files mapped.
    /// Individual files are promoted into `font_system` only when requested or
    /// when a character misses loaded fonts.
    system_db: cosmic_text::fontdb::Database,
    /// Faces in `system_db` already loaded into `font_system`.
    promoted_system_faces: FxHashMap<cosmic_text::fontdb::ID, Option<cosmic_text::fontdb::ID>>,
    /// System family names already promoted into `font_system`.
    promoted_system_families: FxHashSet<String>,
    /// Fallback probes already resolved against `system_db`.
    probed_system_fallbacks: FxHashSet<SystemFallbackProbeKey>,
    /// Characters confirmed absent from every non-forbidden face in `system_db`.
    uncovered_system_chars: FxHashSet<char>,
    /// Compact `cmap` codepoint ranges and `wght` axis bounds parsed lazily on the
    /// first probe of each `system_db` face, avoiding repeated file opens/mmaps.
    system_face_coverage: FxHashMap<cosmic_text::fontdb::ID, SystemFaceCoverage>,
    scratch: ShapeBuffer,
    scratch_line: Option<ShapeLine>,
    /// Bytes of text shaped since `FontSystem::shape_run_cache` was last trimmed.
    shaped_text_len: usize,
    swash_scale_context: ScaleContext,
    /// Reuse the image when rasterization immediately follows measurement.
    /// A clipped glyph may never be requested for rasterization.
    pending_glyph_image: Option<(RenderGlyphParams, swash::scale::image::Image)>,
    /// Contains all already loaded fonts, including all faces. Indexed by `FontId`.
    loaded_fonts: Vec<LoadedFont>,
    /// Caches `loaded_fonts` by face, family and weights, so neither
    /// `load_family` nor `instance_for_weight` loads a font twice. Loaded
    /// fonts outlive `add_fonts`, so this does too.
    loaded_font_ids_by_key: FxHashMap<LoadedFontKey, FontId>,
    /// Caches `font_id_for_cosmic_id` by face and shaped weight.
    font_ids_by_cosmic_id: FxHashMap<(cosmic_text::fontdb::ID, u16), FontId>,
    /// Caches the `FontId`s associated with a specific family to avoid iterating the font database
    /// for every font face in a family.
    font_ids_by_family_cache: FxHashMap<FontKey, SmallVec<[FontId; 4]>>,
    /// Database faces whose family name marks them as emoji fonts, loaded one at a
    /// time only when primary and explicit fallback fonts lack a color glyph.
    emoji_faces: Option<Vec<EmojiFaceCandidate>>,
    system_font_fallback: SystemFontFamily,
    missing_glyph_sink: Option<Arc<dyn MissingGlyphSink>>,
}

struct EmojiFaceCandidate {
    family: SharedString,
    state: EmojiFaceState,
}

#[derive(Clone, Copy)]
enum EmojiFaceState {
    Unloaded {
        id: cosmic_text::fontdb::ID,
        weight: cosmic_text::Weight,
        from_system_db: bool,
    },
    Loaded(FontId),
    Unavailable,
}

struct LoadedFont {
    font: Arc<CosmicTextFont>,
    features: CosmicFontFeatures,
    face_info: FontFaceInfo,
    /// Maps characters to the face's glyphs. `None` for a face without a Unicode `cmap`
    /// subtable.
    charmap: Option<Charmap>,
    /// Every face of each fallback family, in the order the families were
    /// requested, so a character any face covers falls back to its family.
    /// Each family's faces are ordered by how closely they match this face,
    /// so a character several faces cover takes the closest one.
    /// Resolved at load time; `Arc` keeps clone cheap on the per-run hot path.
    user_fallback_chain: Arc<[(FontId, SharedString)]>,
    /// The weight this font is drawn at: a weight on a variable face's weight
    /// axis, or the face's own weight.
    weight: cosmic_text::Weight,
    /// The weight the caller asked for. Fallback faces are picked and
    /// variable fallback faces are drawn at this weight, so a primary face
    /// that lacks the weight doesn't hold its fallbacks back.
    requested_weight: cosmic_text::Weight,
    /// The face's weight axis, if it has one, so `weight` is applied to it.
    weight_axis: Option<WeightAxis>,
    /// The variation coordinates `weight` is drawn with; none for a face
    /// without a weight axis.
    coords: Vec<swash::NormalizedCoord>,
}

/// The normalized variation coordinates that draw `font` at `weight`.
fn coords_of(
    font: &CosmicTextFont,
    weight: cosmic_text::Weight,
    weight_axis: Option<WeightAxis>,
) -> Vec<swash::NormalizedCoord> {
    if weight_axis.is_none() {
        return Vec::new();
    }
    font.as_swash()
        .variations()
        .normalized_coords([(WGHT, weight.0 as f32)])
        .collect()
}

/// The weight axis of a variable font.
const WGHT: swash::Tag = swash::Tag::from_be_bytes(*b"wght");

/// The range of a variable face's weight axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WeightAxis {
    min: u16,
    max: u16,
}

impl WeightAxis {
    /// Reads `font`'s weight axis. A font whose axis is out of order is
    /// treated as having none, since font files are untrusted.
    fn of(font: swash::FontRef<'_>) -> Option<Self> {
        let axis = font.variations().find(|axis| axis.tag() == WGHT)?;
        let min = axis.min_value().round();
        let max = axis.max_value().round();
        if min > max {
            return None;
        }
        Some(Self {
            min: min as u16,
            max: max as u16,
        })
    }

    /// The weight on this axis closest to `weight`.
    fn clamp(self, weight: cosmic_text::Weight) -> cosmic_text::Weight {
        let Self { min, max } = self;
        cosmic_text::Weight(weight.0.clamp(min, max))
    }
}

/// The weight the caller asked for, as cosmic-text stores weights, within the
/// 1 to 1000 OpenType allows, so a weight from outside that range can't load
/// a font of its own.
fn cosmic_weight(weight: gpui::FontWeight) -> cosmic_text::Weight {
    cosmic_text::Weight(weight.0.round().clamp(1., 1000.) as u16)
}

struct FontMatchProperties {
    primary_family_name: SharedString,
    stretch: Stretch,
    style: Style,
    weight: Weight,
    fallback_weight: Weight,
    features: CosmicFontFeatures,
    fallback_chain: Arc<[(FontId, SharedString)]>,
}

impl FontMatchProperties {
    fn attributes<'a>(&'a self, font_id: FontId, family_name: &'a str) -> Attrs<'a> {
        Attrs::new()
            .metadata(span_metadata(font_id, false))
            .family(Family::Name(family_name))
            .stretch(self.stretch)
            .style(self.style)
            .weight(self.weight)
            .font_features(self.features.clone())
    }
}

impl CosmicTextSystem {
    /// Returns the selected face's weight and style, which may differ from the request.
    pub fn font_weight_and_style(
        &self,
        font_id: FontId,
    ) -> Result<(gpui::FontWeight, gpui::FontStyle)> {
        let state = self.0.read();
        let font = state
            .loaded_fonts
            .get(font_id.0)
            .context("invalid font ID")?;
        let face = state
            .font_system
            .db()
            .face(font.font.id())
            .context("font face not found")?;
        let style = match face.style {
            cosmic_text::Style::Normal => gpui::FontStyle::Normal,
            cosmic_text::Style::Italic => gpui::FontStyle::Italic,
            cosmic_text::Style::Oblique => gpui::FontStyle::Oblique,
        };
        Ok((gpui::FontWeight(font.weight.0 as f32), style))
    }

    /// Builds reports for unresolved source indices after an outer text system
    /// has applied its own fallback.
    pub fn missing_glyphs(
        &self,
        text: &str,
        font_runs: &[FontRun],
        missing_text_indices: impl IntoIterator<Item = usize>,
    ) -> Vec<MissingGlyph> {
        self.0
            .read()
            .missing_glyphs(text, font_runs, missing_text_indices)
    }

    fn from_locale_and_system_db(
        locale: String,
        system_db: cosmic_text::fontdb::Database,
        system_font_fallback: impl Into<SystemFontFamily>,
    ) -> Self {
        let mut active_db = cosmic_text::fontdb::Database::new();
        active_db.set_serif_family(system_db.family_name(&Family::Serif));
        active_db.set_sans_serif_family(system_db.family_name(&Family::SansSerif));
        active_db.set_monospace_family(system_db.family_name(&Family::Monospace));
        active_db.set_cursive_family(system_db.family_name(&Family::Cursive));
        active_db.set_fantasy_family(system_db.family_name(&Family::Fantasy));
        let font_system = FontSystem::new_with_locale_and_db(locale, active_db);

        Self(RwLock::new(CosmicTextSystemState {
            system_rendering_mode: SystemTextRenderingMode::default(),
            font_system,
            system_db,
            promoted_system_faces: FxHashMap::default(),
            promoted_system_families: FxHashSet::default(),
            probed_system_fallbacks: FxHashSet::default(),
            uncovered_system_chars: FxHashSet::default(),
            system_face_coverage: FxHashMap::default(),
            scratch: ShapeBuffer::default(),
            scratch_line: None,
            shaped_text_len: 0,
            swash_scale_context: ScaleContext::new(),
            pending_glyph_image: None,
            loaded_fonts: Vec::new(),
            loaded_font_ids_by_key: FxHashMap::default(),
            font_ids_by_cosmic_id: FxHashMap::default(),
            font_ids_by_family_cache: FxHashMap::default(),
            emoji_faces: None,
            system_font_fallback: system_font_fallback.into(),
            missing_glyph_sink: None,
        }))
    }

    pub fn new(system_font_fallback: &str) -> Self {
        let (locale, system_db) = FontSystem::new().into_locale_and_db();
        #[cfg(all(feature = "fontconfig", target_os = "linux", not(target_env = "ohos")))]
        if system_font_fallback == "sans-serif" {
            return Self::from_locale_and_system_db(
                locale,
                system_db,
                SystemFontFamily::Fontconfig(Default::default()),
            );
        }
        Self::from_locale_and_system_db(locale, system_db, system_font_fallback)
    }

    pub fn new_without_system_fonts(system_font_fallback: &str) -> Self {
        Self::from_locale_and_system_db(
            "en-US".to_string(),
            cosmic_text::fontdb::Database::new(),
            system_font_fallback,
        )
    }

    /// Sets the desktop's preferred antialiasing, which text with
    /// [`TextRenderingMode::PlatformDefault`] uses.
    ///
    /// Returns whether the preference changed, in which case windows must repaint their text.
    pub fn set_system_rendering_mode(&self, mode: SystemTextRenderingMode) -> bool {
        let mut state = self.0.write();
        std::mem::replace(&mut state.system_rendering_mode, mode) != mode
    }
}

impl PlatformTextSystem for CosmicTextSystem {
    fn add_fonts(&self, fonts: Vec<Cow<'static, [u8]>>) -> Result<()> {
        self.0.write().add_fonts(fonts)
    }

    fn set_missing_glyph_sink(&self, sink: Option<Arc<dyn MissingGlyphSink>>) {
        self.0.write().missing_glyph_sink = sink;
    }

    fn all_font_names(&self) -> Vec<String> {
        let state = self.0.read();
        let mut result = state
            .font_system
            .db()
            .faces()
            .chain(state.system_db.faces())
            .filter_map(|face| face.families.first().map(|family| family.0.clone()))
            .collect_vec();
        result.sort_unstable();
        result.dedup();
        result
    }

    fn generic_font_family(&self, family: GenericFontFamily) -> Option<SharedString> {
        let state = self.0.read();
        let db = state.font_system.db();
        let faces = || db.faces().chain(state.system_db.faces());
        let generic = match family {
            GenericFontFamily::Serif => Family::Serif,
            GenericFontFamily::SansSerif => Family::SansSerif,
            GenericFontFamily::Monospace => Family::Monospace,
            GenericFontFamily::Cursive => Family::Cursive,
            GenericFontFamily::Fantasy => Family::Fantasy,
        };
        let mapped = db.family_name(&generic);
        let available = |name| {
            faces().any(|face| {
                (generic != Family::Monospace || face.monospaced)
                    && face.families.iter().any(|(family, _)| family == name)
            })
        };
        if available(mapped) {
            return Some(mapped.to_owned().into());
        }
        match generic {
            Family::Monospace => faces()
                .filter(|face| face.monospaced)
                .find_map(|face| face.families.first())
                .map(|(name, _)| name.clone().into()),
            Family::SansSerif => {
                let name = state.system_font_fallback.name(&state.system_db);
                available(name).then(|| name.to_owned().into())
            }
            Family::Name(_) | Family::Serif | Family::Cursive | Family::Fantasy => None,
        }
    }

    fn font_id(&self, font: &Font) -> Result<FontId> {
        let mut state = self.0.write();
        let key = FontKey::new(
            font.family.clone(),
            font.features.clone(),
            font.fallbacks.clone(),
        );
        let candidates = if let Some(font_ids) = state.font_ids_by_family_cache.get(&key) {
            font_ids.as_slice()
        } else {
            let font_ids =
                state.load_family(&font.family, &font.features, font.fallbacks.as_ref())?;
            state.font_ids_by_family_cache.insert(key.clone(), font_ids);
            state.font_ids_by_family_cache[&key].as_ref()
        };

        let candidates: SmallVec<[FontId; 4]> = candidates
            .iter()
            .copied()
            .filter(|&font_id| state.can_be_primary(font_id))
            .collect();
        let ix = find_best_match(font, &candidates, &state)?;
        let font_id = candidates[ix];

        state.instance_for_weight(font_id, key, font.weight)
    }

    fn prewarm_fonts(&self, font_ids: &[FontId]) {
        self.0.write().prewarm_fonts(font_ids);
    }

    fn font_metrics(&self, font_id: FontId) -> FontMetrics {
        let lock = self.0.read();
        let loaded = lock.loaded_font(font_id);
        let metrics = loaded.font.as_swash().metrics(&loaded.coords);
        let bounds = loaded.font.metrics().bounds;
        drop(lock);

        // Fonts declare these heights only since version 2 of the OS/2 table, and swash returns
        // zero for older ones. Measure a letter instead, as the OpenType specification suggests.
        let height = |declared: f32, letter| {
            if declared != 0. {
                return declared;
            }
            self.glyph_for_char(font_id, letter)
                .and_then(|glyph| self.typographic_bounds(font_id, glyph).ok())
                .map_or(declared, |bounds| bounds.bottom())
        };

        FontMetrics {
            units_per_em: metrics.units_per_em as u32,
            ascent: metrics.ascent,
            descent: -metrics.descent,
            line_gap: metrics.leading,
            underline_position: metrics.underline_offset,
            underline_thickness: metrics.stroke_size,
            cap_height: height(metrics.cap_height, 'H'),
            x_height: height(metrics.x_height, 'x'),
            bounding_box: match bounds {
                Some(b) if b.x_min < b.x_max && b.y_min < b.y_max => {
                    Bounds::from_corners(point(b.x_min, b.y_min), point(b.x_max, b.y_max))
                }
                Some(_) | None => Bounds {
                    origin: point(0., -metrics.descent),
                    size: size(metrics.max_width, metrics.ascent + metrics.descent),
                },
            },
        }
    }

    fn typographic_bounds(&self, font_id: FontId, glyph_id: GlyphId) -> Result<Bounds<f32>> {
        let state = &mut *self.0.write();
        let loaded = &state.loaded_fonts[font_id.0];
        let mut scaler = state
            .swash_scale_context
            .builder(loaded.font.as_swash())
            .normalized_coords(&loaded.coords)
            .build();
        let glyph = u16::try_from(glyph_id.0)?;
        let outline = scaler
            .scale_color_outline(glyph)
            .or_else(|| scaler.scale_outline(glyph))
            .context("glyph has no scalable outline")?;
        let bounds = outline.bounds();
        Ok(Bounds::from_corners(
            point(bounds.min.x, bounds.min.y),
            point(bounds.max.x, bounds.max.y),
        ))
    }

    fn advance(&self, font_id: FontId, glyph_id: GlyphId) -> Result<Size<f32>> {
        self.0.read().advance(font_id, glyph_id)
    }

    fn glyph_for_char(&self, font_id: FontId, ch: char) -> Option<GlyphId> {
        self.0.read().glyph_for_char(font_id, ch)
    }

    fn font_data(&self, font_id: FontId) -> Option<FontData> {
        let state = self.0.read();
        let font = state.loaded_fonts.get(font_id.0)?.font.as_peniko();
        let cosmic_text::PenikoFont { data, index } = font;
        let (data, _) = data.into_raw_parts();
        Some(FontData { data, index })
    }

    fn fallback_font(
        &self,
        font_id: FontId,
        character: char,
        excluded: &[FontId],
    ) -> Option<FontId> {
        self.0.write().fallback_font(font_id, character, excluded)
    }

    fn glyph_raster_bounds(&self, params: &RenderGlyphParams) -> Result<Bounds<DevicePixels>> {
        self.0.write().raster_bounds(params)
    }

    fn rasterize_glyph(
        &self,
        params: &RenderGlyphParams,
        raster_bounds: Bounds<DevicePixels>,
    ) -> Result<(Size<DevicePixels>, Vec<u8>)> {
        self.0.write().rasterize_glyph(params, raster_bounds)
    }

    fn layout_line(&self, text: &str, font_size: Pixels, runs: &[FontRun]) -> LineLayout {
        let mut state = self.0.write();
        let layout = state.layout_line(text, font_size, runs);
        if let Some(sink) = state.missing_glyph_sink.clone() {
            let indices = layout
                .runs
                .iter()
                .flat_map(|run| &run.glyphs)
                .filter(|glyph| glyph.id == GlyphId(0))
                .map(|glyph| glyph.index);
            let missing = state.missing_glyphs(text, runs, indices);
            drop(state);
            sink.report(missing);
        }
        layout
    }

    fn recommended_rendering_mode(
        &self,
        _font_id: FontId,
        _font_size: Pixels,
    ) -> TextRenderingMode {
        self.0.read().system_rendering_mode.into()
    }
}

impl CosmicTextSystemState {
    /// Whether a face can be a primary font. The editor measures layout with the width of 'm'
    /// and would panic without it. Faces without one, such as Arabic, Devanagari and emoji
    /// fonts, still serve as fallback fonts.
    fn can_be_primary(&self, font_id: FontId) -> bool {
        // HACK: To let the storybook run and render Windows caption icons. We should actually do better font fallback.
        let allowed_bad_font_names = [
            "SegoeFluentIcons", // NOTE: Segoe fluent icons postscript name is inconsistent
            "Segoe Fluent Icons",
        ];
        let LoadedFont { font, charmap, .. } = self.loaded_font(font_id);
        charmap.and_then(|charmap| charmap.map(font, 'm')).is_some()
            || self.font_system.db().face(font.id()).is_some_and(|face| {
                allowed_bad_font_names.contains(&face.post_script_name.as_str())
            })
    }

    fn loaded_font(&self, font_id: FontId) -> &LoadedFont {
        &self.loaded_fonts[font_id.0]
    }

    fn font_match_properties(&self, font_id: FontId) -> Option<FontMatchProperties> {
        let loaded_font = self.loaded_fonts.get(font_id.0)?;
        let Some(face) = self.font_system.db().face(loaded_font.font.id()) else {
            log::warn!("font face not found in database for font_id {:?}", font_id);
            return None;
        };
        let Some(first_family) = face.families.first() else {
            log::warn!("font face has no family names for font_id {:?}", font_id);
            return None;
        };

        Some(FontMatchProperties {
            primary_family_name: first_family.0.clone().into(),
            stretch: face.stretch,
            style: face.style,
            weight: loaded_font.weight,
            fallback_weight: loaded_font.requested_weight,
            features: loaded_font.features.clone(),
            fallback_chain: Arc::clone(&loaded_font.user_fallback_chain),
        })
    }

    fn fallback_font(
        &mut self,
        font_id: FontId,
        character: char,
        excluded: &[FontId],
    ) -> Option<FontId> {
        let properties = self.font_match_properties(font_id)?;
        let excluded_faces: SmallVec<[_; 4]> = std::iter::once(font_id)
            .chain(excluded.iter().copied())
            .filter_map(|id| self.loaded_fonts.get(id.0))
            .map(|face| face.font.id())
            .collect();

        for &(fallback_id, ref family) in &*properties.fallback_chain {
            let loaded = self.loaded_font(fallback_id);
            let face_id = loaded.font.id();
            if excluded_faces.contains(&face_id)
                || !charmap_covers(&self.loaded_fonts, fallback_id, character)
            {
                continue;
            }
            let weight = self
                .fallback_attributes(&properties, fallback_id, family)
                .weight;
            if loaded.weight == weight {
                return Some(fallback_id);
            }
            if let std::result::Result::Ok(fallback_id) =
                self.font_id_for_cosmic_id(face_id, weight)
            {
                return Some(fallback_id);
            }
        }

        let attrs = properties.attributes(font_id, &properties.primary_family_name);
        let scripts = match character.script() {
            Script::Common | Script::Inherited | Script::Latin | Script::Unknown => None,
            script => Some(script),
        };
        if !self.system_db.is_empty() && !self.uncovered_system_chars.contains(&character) {
            let excluded_sources: SmallVec<[ExcludedFace; 4]> = excluded_faces
                .iter()
                .filter_map(|&id| self.font_system.db().face(id))
                .map(ExcludedFace::from_face)
                .collect();
            self.promote_system_fallback_for_char(
                character,
                scripts.as_slice(),
                attrs.weight,
                attrs.style,
                attrs.stretch,
                None,
                &excluded_sources,
            );
        }
        let matches = self.font_system.get_font_matches(&attrs);
        let default_families = [&attrs.family];
        let mut utf8 = [0; 4];
        let mut candidates = FontFallbackIter::new(
            &mut self.font_system,
            &matches,
            &default_families,
            scripts.as_slice(),
            character.encode_utf8(&mut utf8),
            attrs.weight,
        );
        let candidate = candidates.find(|font| {
            !excluded_faces.contains(&font.id())
                && Charmap::of(font.data(), font.as_peniko().index)
                    .is_some_and(|charmap| charmap.map(font, character).is_some())
        })?;
        self.font_id_for_cosmic_id(candidate.id(), attrs.weight)
            .ok()
    }

    fn prewarm_fonts(&mut self, font_ids: &[FontId]) {
        for &font_id in font_ids {
            let Some(properties) = self.font_match_properties(font_id) else {
                continue;
            };
            let primary_attributes =
                properties.attributes(font_id, &properties.primary_family_name);
            self.font_system.get_font_matches(&primary_attributes);

            for (fallback_id, fallback_name) in &*properties.fallback_chain {
                let fallback_attributes =
                    self.fallback_attributes(&properties, *fallback_id, fallback_name);
                self.font_system.get_font_matches(&fallback_attributes);
            }
        }
    }

    #[profiling::function]
    fn add_fonts(&mut self, fonts: Vec<Cow<'static, [u8]>>) -> Result<()> {
        self.font_ids_by_family_cache.clear();
        self.emoji_faces = None;
        self.clear_shaped_words();
        let db = self.font_system.db_mut();
        for bytes in fonts {
            db.load_font_source(cosmic_text::fontdb::Source::Binary(Arc::new(bytes)));
        }
        Ok(())
    }

    #[profiling::function]
    fn load_family(
        &mut self,
        name: &str,
        features: &FontFeatures,
        fallbacks: Option<&FontFallbacks>,
    ) -> Result<SmallVec<[FontId; 4]>> {
        let loaded_font_key = FontKey::new(
            SharedString::from(name.to_owned()),
            features.clone(),
            fallbacks.cloned(),
        );

        // recurse with `fallbacks = None` so a fallback family cannot pull in
        // another chain. missing fallback families are dropped so a typo in
        // settings still lets the primary family load.
        let fallback_families: Vec<SmallVec<[(FontId, SharedString); 4]>> = match fallbacks {
            Some(fallbacks) if !fallbacks.fallback_list().is_empty() => {
                let mut fallback_families = Vec::new();
                for fallback_name in fallbacks.fallback_list() {
                    let fb_key = FontKey::new(
                        SharedString::from(fallback_name.clone()),
                        features.clone(),
                        None,
                    );
                    let fb_ids = if let Some(cached) = self.font_ids_by_family_cache.get(&fb_key) {
                        cached.clone()
                    } else {
                        let loaded = self.load_family(fallback_name, features, None)?;
                        self.font_ids_by_family_cache.insert(fb_key, loaded.clone());
                        loaded
                    };
                    let mut faces = SmallVec::new();
                    for fb_id in fb_ids {
                        let db_id = self.loaded_fonts[fb_id.0].font.id();
                        if let Some(face) = self.font_system.db().face(db_id)
                            && let Some(family) = face.families.first()
                        {
                            faces.push((fb_id, SharedString::from(family.0.clone())));
                        }
                    }
                    fallback_families.push(faces);
                }
                fallback_families
            }
            _ => Vec::new(),
        };

        let name = match name {
            ".SystemUIFont" => self.system_font_fallback.name(&self.system_db),
            name => name,
        }
        .to_owned();
        self.promote_system_family(&name);

        let faces_named = |db: &cosmic_text::fontdb::Database, is_name: &dyn Fn(&str) -> bool| {
            db.faces()
                .filter(|face| face.families.iter().any(|family| is_name(&family.0)))
                .map(|face| face.id)
                .collect::<SmallVec<[_; 4]>>()
        };
        // The exact spelling goes first, which keeps apart families that differ only in case.
        let mut families = faces_named(self.font_system.db(), &|family| family == name);
        if families.is_empty() {
            self.promote_system_family_ignore_ascii_case(&name);
            families = faces_named(self.font_system.db(), &|family| {
                family.eq_ignore_ascii_case(&name)
            });
        }

        // Load a variable face once per named instance weight, so that
        // asking for bold picks the Bold instance instead of drawing the
        // default instance for every weight.
        let families = families
            .into_iter()
            .flat_map(|id| self.weights_of(id).into_iter().map(move |w| (id, w)))
            .collect::<SmallVec<[_; 4]>>();

        let cosmic_features = cosmic_font_features(features);

        let mut loaded_font_ids = SmallVec::new();
        for (database_id, (weight, weight_axis)) in families {
            let key = LoadedFontKey {
                database_id,
                font: loaded_font_key.clone(),
                weight: weight.0,
                requested_weight: weight.0,
            };
            let user_fallback_chain = self.fallback_chain_for_face(
                fallback_families.iter().map(|faces| faces.as_slice()),
                database_id,
                weight,
            );
            if let Some(&font_id) = self.loaded_font_ids_by_key.get(&key) {
                self.loaded_fonts[font_id.0].user_fallback_chain = user_fallback_chain;
                loaded_font_ids.push(font_id);
                continue;
            }

            let font = self
                .font_system
                .get_font(
                    database_id,
                    if weight_axis.is_some() {
                        weight
                    } else {
                        cosmic_text::Weight::NORMAL
                    },
                )
                .context("Could not load font")?;

            let font_id = FontId(self.loaded_fonts.len());
            loaded_font_ids.push(font_id);
            let coords = coords_of(&font, weight, weight_axis);
            self.loaded_fonts.push(LoadedFont {
                font,
                features: cosmic_features.clone(),
                face_info: font_face_info(self.font_system.db(), database_id),
                charmap: charmap_of(self.font_system.db(), database_id),
                user_fallback_chain,
                weight,
                requested_weight: weight,
                weight_axis,
                coords,
            });
            self.loaded_font_ids_by_key.insert(key, font_id);
        }

        Ok(loaded_font_ids)
    }

    /// Returns `font_id` drawn at `requested_weight` where its weight axis
    /// allows, with its fallback faces picked for `requested_weight`.
    ///
    /// `find_best_match` only chooses among the loaded faces and named
    /// instances, so a weight between two instances, or any weight of a
    /// variable face without named instances, needs a font of its own. So
    /// does a weight the primary family lacks when it has fallbacks, whose
    /// faces may have it.
    fn instance_for_weight(
        &mut self,
        font_id: FontId,
        font_key: FontKey,
        requested_weight: gpui::FontWeight,
    ) -> Result<FontId> {
        let requested_weight = cosmic_weight(requested_weight);
        let LoadedFont {
            font,
            features,
            face_info,
            charmap,
            user_fallback_chain,
            weight: loaded_weight,
            requested_weight: loaded_requested_weight,
            weight_axis,
            coords,
        } = self.loaded_font(font_id);
        let weight = weight_axis.map_or(*loaded_weight, |axis| axis.clamp(requested_weight));
        let requested_weight = if user_fallback_chain.is_empty() {
            weight
        } else {
            requested_weight
        };
        if weight == *loaded_weight && requested_weight == *loaded_requested_weight {
            return Ok(font_id);
        }

        let database_id = font.id();
        let user_fallback_chain = self.fallback_chain_for_face(
            user_fallback_chain.chunk_by(|(_, family), (_, next_family)| family == next_family),
            database_id,
            requested_weight,
        );
        let key = LoadedFontKey {
            database_id,
            font: font_key,
            weight: weight.0,
            requested_weight: requested_weight.0,
        };
        if let Some(&instance_id) = self.loaded_font_ids_by_key.get(&key) {
            self.loaded_fonts[instance_id.0].user_fallback_chain = user_fallback_chain;
            return Ok(instance_id);
        }

        let weight_axis = *weight_axis;
        let features = features.clone();
        let face_info = face_info.clone();
        let charmap = *charmap;
        let (font, coords) = if weight == *loaded_weight {
            (Arc::clone(font), coords.clone())
        } else {
            let font = self
                .font_system
                .get_font(database_id, weight)
                .context("could not load font at the requested weight")?;
            let coords = coords_of(&font, weight, weight_axis);
            (font, coords)
        };
        let instance_id = FontId(self.loaded_fonts.len());
        self.loaded_fonts.push(LoadedFont {
            font,
            features,
            face_info,
            charmap,
            user_fallback_chain,
            weight,
            requested_weight,
            weight_axis,
            coords,
        });
        self.loaded_font_ids_by_key.insert(key, instance_id);
        Ok(instance_id)
    }

    /// The fallback chain of a primary face: each family's faces in turn,
    /// those matching the face's style first, then those closest to `weight`.
    fn fallback_chain_for_face<'a>(
        &self,
        fallback_families: impl IntoIterator<Item = &'a [(FontId, SharedString)]>,
        database_id: cosmic_text::fontdb::ID,
        weight: cosmic_text::Weight,
    ) -> Arc<[(FontId, SharedString)]> {
        let db = self.font_system.db();
        let style = db.face(database_id).map(|face| face.style);
        fallback_families
            .into_iter()
            .flat_map(|faces| {
                let mut faces = faces.to_vec();
                faces.sort_by_key(|(font_id, _)| {
                    let loaded = &self.loaded_fonts[font_id.0];
                    let face_style = db.face(loaded.font.id()).map(|face| face.style);
                    (face_style != style, loaded.weight.0.abs_diff(weight.0))
                });
                faces
            })
            .collect()
    }

    /// Attributes that select the fallback face `font_id` itself, rather than
    /// the face of its family closest to the primary font. A variable
    /// fallback face is drawn at the requested weight where its axis allows.
    fn fallback_attributes<'a>(
        &self,
        properties: &'a FontMatchProperties,
        font_id: FontId,
        family_name: &'a str,
    ) -> Attrs<'a> {
        let loaded = self.loaded_font(font_id);
        let style = self
            .font_system
            .db()
            .face(loaded.font.id())
            .map_or(properties.style, |face| face.style);
        properties
            .attributes(font_id, family_name)
            .weight(
                loaded
                    .weight_axis
                    .map_or(loaded.weight, |axis| axis.clamp(properties.fallback_weight)),
            )
            .style(style)
    }

    /// Returns the weights to load a face at, and its weight axis if it has
    /// one: the weights of a variable face's named instances, or the face's
    /// own weight. Reads the face data directly so probing does not cache a
    /// `Weight::NORMAL` font instance in `cosmic_text::FontSystem`.
    fn weights_of(
        &self,
        id: cosmic_text::fontdb::ID,
    ) -> SmallVec<[(cosmic_text::Weight, Option<WeightAxis>); 4]> {
        let own = self
            .font_system
            .db()
            .face(id)
            .map_or(cosmic_text::Weight::NORMAL, |face| face.weight);
        let variable = self
            .font_system
            .db()
            .with_face_data(id, |data, face_index| {
                let font = swash::FontRef::from_index(data, face_index as usize)?;
                let weight_axis = WeightAxis::of(font)?;
                let axis = font.variations().position(|axis| axis.tag() == WGHT)?;
                let mut weights: SmallVec<[(cosmic_text::Weight, Option<WeightAxis>); 4]> =
                    SmallVec::new();
                for instance in font.instances() {
                    if let Some(value) = instance.values().nth(axis) {
                        let weight = cosmic_text::Weight(value.round() as u16);
                        weights.push((weight_axis.clamp(weight), Some(weight_axis)));
                    }
                }
                if weights.is_empty() {
                    weights.push((weight_axis.clamp(own), Some(weight_axis)));
                }
                weights.sort_by_key(|(weight, _)| weight.0);
                weights.dedup();
                Some(weights)
            })
            .flatten();
        if let Some(weights) = variable {
            weights
        } else {
            smallvec::smallvec![(own, None)]
        }
    }

    fn advance(&self, font_id: FontId, glyph_id: GlyphId) -> Result<Size<f32>> {
        let loaded = self.loaded_font(font_id);
        let glyph_metrics = loaded.font.as_swash().glyph_metrics(&loaded.coords);
        Ok(Size {
            width: glyph_metrics.advance_width(glyph_id.0 as u16),
            height: glyph_metrics.advance_height(glyph_id.0 as u16),
        })
    }

    fn glyph_for_char(&self, font_id: FontId, ch: char) -> Option<GlyphId> {
        let LoadedFont { font, charmap, .. } = self.loaded_font(font_id);
        charmap.and_then(|charmap| charmap.map(font, ch))
    }

    fn raster_bounds(&mut self, params: &RenderGlyphParams) -> Result<Bounds<DevicePixels>> {
        let Some(image) = self.render_glyph_image(params)? else {
            return Ok(Bounds::default());
        };
        let bounds = Bounds {
            origin: point(image.placement.left.into(), (-image.placement.top).into()),
            size: size(image.placement.width.into(), image.placement.height.into()),
        };
        if !bounds.is_zero() {
            self.pending_glyph_image = Some((params.clone(), image));
        }
        Ok(bounds)
    }

    #[profiling::function]
    fn rasterize_glyph(
        &mut self,
        params: &RenderGlyphParams,
        glyph_bounds: Bounds<DevicePixels>,
    ) -> Result<(Size<DevicePixels>, Vec<u8>)> {
        if glyph_bounds.size.width.0 == 0 || glyph_bounds.size.height.0 == 0 {
            anyhow::bail!("glyph bounds are empty");
        }

        let mut image = match self.pending_glyph_image.take_if(|(key, _)| key == params) {
            Some((_, image)) => image,
            None => self
                .render_glyph_image(params)?
                .context("no glyph image for nonempty raster bounds")?,
        };
        let bitmap_size = glyph_bounds.size;
        match image.content {
            swash::scale::image::Content::Color | swash::scale::image::Content::SubpixelMask => {
                // Convert from RGBA to BGRA. Swash blends color layers into premultiplied pixels.
                let premultiplied = match image.source {
                    Source::ColorOutline(_) => true,
                    Source::ColorBitmap(_) | Source::Bitmap(_) | Source::Outline => false,
                };
                for pixel in image.data.chunks_exact_mut(4) {
                    if premultiplied {
                        swap_rgba_pa_to_bgra(pixel);
                    } else {
                        pixel.swap(0, 2);
                    }
                }
                Ok((bitmap_size, image.data))
            }
            swash::scale::image::Content::Mask => {
                if params.is_emoji {
                    // Only reached when swash fell back to the plain outline for a glyph sent
                    // to the BGRA polychrome atlas; emoji drawn in color are `Content::Color`.
                    // Draw it black, as DirectWrite does.
                    let expanded = image.data.iter().flat_map(|&a| [0, 0, 0, a]).collect();
                    Ok((bitmap_size, expanded))
                } else if params.subpixel_rendering {
                    // We must always return RGBA data when subpixel rendering is requested.
                    let expanded = image.data.iter().flat_map(|&a| [a, a, a, a]).collect();
                    Ok((bitmap_size, expanded))
                } else {
                    Ok((bitmap_size, image.data))
                }
            }
        }
    }

    fn render_glyph_image(
        &mut self,
        params: &RenderGlyphParams,
    ) -> Result<Option<swash::scale::image::Image>> {
        let loaded_font = &self.loaded_fonts[params.font_id.0];
        let font_ref = loaded_font.font.as_swash();
        let pixel_size = f32::from(params.font_size);

        let subpixel_offset = Vector::new(
            params.subpixel_variant.x as f32 / SUBPIXEL_VARIANTS_X as f32,
            params.subpixel_variant.y as f32 / SUBPIXEL_VARIANTS_Y as f32,
        );

        let mut scaler = self
            .swash_scale_context
            .builder(font_ref)
            .size(pixel_size * params.scale_factor)
            .hint(true)
            .normalized_coords(&loaded_font.coords)
            .build();

        let sources: &[Source] = if params.is_emoji {
            &[
                Source::ColorOutline(0),
                Source::ColorBitmap(StrikeWith::BestFit),
                Source::Outline,
            ]
        } else {
            &[Source::Bitmap(StrikeWith::ExactSize), Source::Outline]
        };

        let mut renderer = Render::new(sources);
        if params.subpixel_rendering {
            // There seems to be a bug in Swash where the B and R values are swapped.
            renderer
                .format(Format::subpixel_bgra())
                .offset(subpixel_offset);
        } else {
            renderer.format(Format::Alpha).offset(subpixel_offset);
        }

        let glyph_id: u16 = params.glyph_id.0.try_into()?;
        Ok(renderer.render(&mut scaler, glyph_id))
    }

    /// This is used when cosmic_text has chosen a fallback font instead of using the requested
    /// font, typically to handle some unicode characters. When this happens, `loaded_fonts` may not
    /// yet have an entry for this fallback font, and so one is added.
    ///
    /// Note that callers shouldn't use this `FontId` somewhere that will retrieve the corresponding
    /// `LoadedFont.features`, as it will have an arbitrarily chosen or empty value. The only
    /// current use of this field is for the *input* of `layout_line`, and so it's fine to use
    /// `font_id_for_cosmic_id` when computing the *output* of `layout_line`.
    fn font_id_for_cosmic_id(
        &mut self,
        id: cosmic_text::fontdb::ID,
        weight: cosmic_text::Weight,
    ) -> Result<FontId> {
        // For a variable face, the font must match the weight the glyph was
        // shaped at. Results are cached, since fallback glyphs land here on
        // every layout.
        if let Some(&font_id) = self.font_ids_by_cosmic_id.get(&(id, weight.0)) {
            return Ok(font_id);
        }
        if let Some(ix) = self.loaded_fonts.iter().position(|loaded_font| {
            loaded_font.font.id() == id
                && (loaded_font.weight_axis.is_none() || loaded_font.weight == weight)
        }) {
            self.font_ids_by_cosmic_id
                .insert((id, weight.0), FontId(ix));
            Ok(FontId(ix))
        } else {
            let asked = weight;
            let weight_axis = self
                .weights_of(id)
                .iter()
                .find_map(|(_, weight_axis)| *weight_axis);
            let weight = if weight_axis.is_some() {
                weight
            } else {
                cosmic_text::Weight::NORMAL
            };
            let font = self
                .font_system
                .get_font(id, weight)
                .context("failed to get fallback font from cosmic-text font system")?;
            let face_weight = self
                .font_system
                .db()
                .face(id)
                .context("fallback font face not found in cosmic-text database")?
                .weight;

            let font_id = FontId(self.loaded_fonts.len());
            let weight = if weight_axis.is_some() {
                weight
            } else {
                face_weight
            };
            let coords = coords_of(&font, weight, weight_axis);
            self.loaded_fonts.push(LoadedFont {
                font,
                features: CosmicFontFeatures::new(),
                face_info: font_face_info(self.font_system.db(), id),
                charmap: charmap_of(self.font_system.db(), id),
                user_fallback_chain: Arc::from(Vec::new()),
                weight,
                requested_weight: weight,
                weight_axis,
                coords,
            });
            self.font_ids_by_cosmic_id.insert((id, asked.0), font_id);

            Ok(font_id)
        }
    }

    #[profiling::function]
    fn layout_line(&mut self, text: &str, font_size: Pixels, font_runs: &[FontRun]) -> LineLayout {
        if contains_paragraph_separator(text) {
            self.layout_line_with_separators(text, font_size, font_runs)
        } else {
            self.layout_line_no_separators(text, font_size, font_runs, true)
        }
    }

    fn layout_line_with_separators(
        &mut self,
        text: &str,
        font_size: Pixels,
        font_runs: &[FontRun],
    ) -> LineLayout {
        let mut layout = LineLayout {
            font_size,
            len: text.len(),
            ..Default::default()
        };
        let mut paragraph_start = 0;
        let mut font_runs = font_runs.iter().copied().peekable();

        for (separator_start, separator) in text
            .char_indices()
            .filter(|(_, character)| is_paragraph_separator(*character))
        {
            let separator_end = separator_start + separator.len_utf8();
            self.shape_segment(
                text,
                paragraph_start..separator_start,
                font_size,
                &mut font_runs,
                &mut layout,
            );
            self.shape_segment(
                text,
                separator_start..separator_end,
                font_size,
                &mut font_runs,
                &mut layout,
            );
            paragraph_start = separator_end;
        }

        self.shape_segment(
            text,
            paragraph_start..text.len(),
            font_size,
            &mut font_runs,
            &mut layout,
        );

        layout
    }

    fn shape_segment(
        &mut self,
        text: &str,
        range: Range<usize>,
        font_size: Pixels,
        font_runs: &mut Peekable<impl Iterator<Item = FontRun>>,
        layout: &mut LineLayout,
    ) {
        if range.is_empty() {
            return;
        }

        let segment_font_runs = take_font_runs(font_runs, range.len());
        let segment = self.layout_line_no_separators(
            &text[range.clone()],
            font_size,
            &segment_font_runs,
            range.start == 0,
        );

        // A separator draws nothing and takes no space, though a font may have a glyph for it.
        if !text[range.clone()].starts_with(is_paragraph_separator) {
            for mut run in segment.runs {
                run.glyphs.translate(range.start, layout.width);
                if let Some(same_run) = layout
                    .runs
                    .last_mut()
                    .filter(|last| last.font_id == run.font_id)
                {
                    same_run.glyphs.append(&mut run.glyphs);
                } else {
                    layout.runs.push(run);
                }
            }
            layout.width += segment.width;
        }

        layout.ascent = layout.ascent.max(segment.ascent);
        layout.descent = layout.descent.max(segment.descent);
    }

    fn layout_line_no_separators(
        &mut self,
        text: &str,
        font_size: Pixels,
        font_runs: &[FontRun],
        first_segment: bool,
    ) -> LineLayout {
        let mut attrs_list = AttrsList::new(&Attrs::new());
        let mut offs = 0;
        let mut max_ascent = 0.0f32;
        let mut max_descent = 0.0f32;
        let mut prev_font_id = None;
        for run in font_runs {
            if run.len == 0 && !text.is_empty() {
                continue;
            }
            let run_end = offs + run.len;

            if prev_font_id != Some(run.font_id) {
                prev_font_id = Some(run.font_id);
                let metrics = self.loaded_font(run.font_id).font.metrics();
                if metrics.units_per_em > 0 {
                    let upem = f32::from(metrics.units_per_em);
                    max_ascent = max_ascent.max(f32::from(font_size) * (metrics.ascent / upem));
                    max_descent = max_descent.max(f32::from(font_size) * (-metrics.descent / upem));
                }
            }

            let Some(properties) = self.font_match_properties(run.font_id) else {
                offs = run_end;
                continue;
            };

            let primary_attrs = properties.attributes(run.font_id, &properties.primary_family_name);
            let fallback_attrs: SmallVec<[Attrs<'_>; 4]> = properties
                .fallback_chain
                .iter()
                .map(|(font_id, family_name)| {
                    self.fallback_attributes(&properties, *font_id, family_name)
                })
                .collect();

            let spans = if properties.fallback_chain.is_empty() {
                let mut spans = SmallVec::<[RunSpan; 4]>::new();
                spans.push(RunSpan {
                    start: offs,
                    end: run_end,
                    slot: None,
                    font_id: run.font_id,
                });
                spans
            } else {
                let loaded_fonts = &self.loaded_fonts;
                let covers = |id: FontId, ch: char| charmap_covers(loaded_fonts, id, ch);
                compute_run_spans(
                    text,
                    offs,
                    run.len,
                    run.font_id,
                    &properties.fallback_chain,
                    &covers,
                )
            };

            for span in spans {
                let attrs = match span.slot {
                    None => &primary_attrs,
                    Some(ix) => &fallback_attrs[ix],
                };
                attrs_list.add_span(span.start..span.end, attrs);
            }
            self.add_emoji_spans(text, offs, run, &properties, &mut attrs_list);
            offs = run_end;
        }

        // Even a single partial span can split a word from the default attributes.
        let has_partial_span = attrs_list
            .spans_iter()
            .next()
            .is_some_and(|(range, _)| *range != (0..text.len()));
        let shared_words = mark_right_to_left_spans(text, offs, &mut attrs_list)
            .then(|| std::mem::take(&mut self.font_system.shape_run_cache));

        if offs < text.len() {
            self.ensure_default_system_font_promoted();
        }
        let shaping = cosmic_text::Shaping::Advanced;
        let mut line = if let Some(mut line) = self.scratch_line.take_if(|_| first_segment) {
            line.build(&mut self.font_system, text, &attrs_list, shaping, 4);
            line
        } else {
            ShapeLine::new(&mut self.font_system, text, &attrs_list, shaping, 4)
        };
        let mut promoted_any = false;
        while self.promote_missing_system_fallbacks(text, offs, &attrs_list, &line) {
            promoted_any = true;
            line.build(&mut self.font_system, text, &attrs_list, shaping, 4);
        }
        let line_is_rtl = line.rtl;
        if let Some(shared_words) = shared_words {
            self.font_system.shape_run_cache = if promoted_any {
                Default::default()
            } else {
                shared_words
            };
        } else {
            self.trim_shaped_words(text.len());
        }
        if has_partial_span {
            order_runs_in_rtl_words(&mut line);
        }
        let mut layout_lines = Vec::with_capacity(1);
        line.layout_to_buffer(
            &mut self.scratch,
            f32::from(font_size),
            None, // We do our own wrapping
            // With `Wrap::None`, cosmic-text 0.19 drops a number at the start of a
            // right-to-left line. Fixed by https://github.com/pop-os/cosmic-text/pull/514,
            // not released yet. Without a width, `Wrap::Word` keeps one line.
            cosmic_text::Wrap::Word,
            Ellipsize::None,
            None,
            &mut layout_lines,
            None,
            cosmic_text::Hinting::Disabled,
        );

        if first_segment {
            self.scratch_line = (text.len() <= SHAPED_TEXT_BEFORE_TRIM).then_some(line);
        }

        let Some(mut layout) = layout_lines.pop() else {
            return LineLayout {
                font_size,
                width: Pixels::ZERO,
                ascent: max_ascent.into(),
                descent: max_descent.into(),
                runs: Vec::new(),
                len: text.len(),
            };
        };

        if line_is_rtl {
            // cosmic-text lays a right-to-left line out from its right edge, so
            // its glyphs come back in right-to-left order. GPUI's wrapping and
            // painting expect visual order, left to right, as DirectWrite and
            // Core Text return.
            layout.glyphs.reverse();
        }

        // GPUI takes the edge of a cluster from its first glyph, so the glyphs that take up space
        // stay in visual order. A mark can come before its letter, and is placed away from that edge.
        for cluster in layout.glyphs.chunk_by_mut(|a, b| a.start == b.start) {
            cluster.sort_by_key(|glyph| glyph.w == 0.);
        }

        let mut runs: Vec<ShapedRun> = Vec::new();
        for group in layout.glyphs.chunk_by(|a, b| {
            span_font_id(a.metadata) == span_font_id(b.metadata)
                && a.font_id == b.font_id
                && a.font_weight == b.font_weight
        }) {
            let glyph = &group[0];
            let mut font_id = span_font_id(glyph.metadata);
            let mut loaded_font = self.loaded_font(font_id);
            if loaded_font.font.id() != glyph.font_id
                || (loaded_font.weight_axis.is_some() && loaded_font.weight != glyph.font_weight)
            {
                match self.font_id_for_cosmic_id(glyph.font_id, glyph.font_weight) {
                    std::result::Result::Ok(resolved_id) => {
                        font_id = resolved_id;
                        loaded_font = self.loaded_font(font_id);
                    }
                    Err(error) => {
                        log::warn!(
                            "failed to resolve cosmic font id {:?}: {error:#}",
                            glyph.font_id
                        );
                        continue;
                    }
                }
            }
            // Neighboring spans can fall back to the same face.
            let run = if let Some(last_run) = runs
                .last_mut()
                .filter(|last_run| last_run.font_id == font_id)
            {
                last_run
            } else {
                runs.push_mut(ShapedRun {
                    font_id,
                    glyphs: gpui::ShapedGlyphs::with_capacity(group.len()),
                })
            };
            for glyph in group {
                let id = GlyphId(glyph.glyph_id.into());
                run.glyphs.push(ShapedGlyph {
                    id,
                    position: point(
                        (glyph.x + glyph.x_offset * f32::from(font_size)).into(),
                        (glyph.y - glyph.y_offset * f32::from(font_size)).into(),
                    ),
                    index: glyph.start,
                    is_emoji: loaded_font.face_info.is_color_glyph(id),
                });
            }
        }

        let (ascent, descent) = if max_ascent > 0.0 || max_descent > 0.0 {
            (max_ascent, max_descent)
        } else {
            (layout.max_ascent, layout.max_descent)
        };

        LineLayout {
            font_size,
            width: layout.w.into(),
            ascent: ascent.into(),
            descent: descent.into(),
            runs,
            len: text.len(),
        }
    }

    fn draws_in_color(&self, font_id: FontId, character: char) -> bool {
        self.glyph_for_char(font_id, character)
            .is_some_and(|glyph| self.loaded_font(font_id).face_info.is_color_glyph(glyph))
    }

    // An application can choose an emoji font without colors on purpose.
    fn font_handles_emoji(&self, font_id: FontId, family: &str, character: char) -> bool {
        self.draws_in_color(font_id, character)
            || (is_emoji_family(family) && self.glyph_for_char(font_id, character).is_some())
    }

    fn ensure_emoji_faces(&mut self) {
        if self.emoji_faces.is_some() {
            return;
        }
        let mut faces: Vec<EmojiFaceCandidate> = self
            .font_system
            .db()
            .faces()
            .filter_map(|face| {
                let (family, _) = face.families.first()?;
                is_emoji_family(family).then(|| EmojiFaceCandidate {
                    family: SharedString::from(family.clone()),
                    state: EmojiFaceState::Unloaded {
                        id: face.id,
                        weight: face.weight,
                        from_system_db: false,
                    },
                })
            })
            .collect();
        if !self.system_db.is_empty() {
            faces.extend(self.system_db.faces().filter_map(|face| {
                if self.promoted_system_faces.contains_key(&face.id) {
                    return None;
                }
                let (family, _) = face.families.first()?;
                is_emoji_family(family).then(|| EmojiFaceCandidate {
                    family: SharedString::from(family.clone()),
                    state: EmojiFaceState::Unloaded {
                        id: face.id,
                        weight: face.weight,
                        from_system_db: true,
                    },
                })
            }));
        }
        self.emoji_faces = Some(faces);
    }

    fn find_color_emoji_font(&mut self, character: char) -> Option<(FontId, SharedString)> {
        self.ensure_emoji_faces();
        let count = self.emoji_faces.as_ref().map_or(0, Vec::len);
        for index in 0..count {
            let state = self.emoji_faces.as_ref()?[index].state;
            let font_id = match state {
                EmojiFaceState::Loaded(font_id) => Some(font_id),
                EmojiFaceState::Unavailable => None,
                EmojiFaceState::Unloaded {
                    id,
                    weight,
                    from_system_db,
                } => {
                    let loaded = if from_system_db {
                        self.promote_system_face(id);
                        self.promoted_system_faces
                            .get(&id)
                            .copied()
                            .flatten()
                            .and_then(|promoted_id| {
                                self.font_id_for_cosmic_id(promoted_id, weight).log_err()
                            })
                    } else {
                        self.font_id_for_cosmic_id(id, weight).log_err()
                    };
                    if let Some(faces) = self.emoji_faces.as_mut() {
                        faces[index].state = match loaded {
                            Some(font_id) => EmojiFaceState::Loaded(font_id),
                            None => EmojiFaceState::Unavailable,
                        };
                    }
                    loaded
                }
            };
            if let Some(font_id) = font_id
                && self.draws_in_color(font_id, character)
            {
                let family = self.emoji_faces.as_ref()?[index].family.clone();
                return Some((font_id, family));
            }
        }
        None
    }

    /// Gives the emoji of a run a font that draws them in color, if there is one. The first font
    /// that has an emoji is often a text font, which draws it as a black outline.
    fn add_emoji_spans(
        &mut self,
        text: &str,
        run_start: usize,
        run: &FontRun,
        properties: &FontMatchProperties,
        attrs_list: &mut AttrsList,
    ) {
        let run_text = text.get(run_start..run_start + run.len);
        let run_text = run_text.unwrap_or_default();
        if run_text.is_ascii() || !run_text.contains(asks_for_emoji) {
            return;
        }
        for (offset, grapheme) in run_text.grapheme_indices(true) {
            let Some(character) = grapheme.chars().next() else {
                continue;
            };
            if !has_emoji_presentation(grapheme) {
                continue;
            }
            if self.font_handles_emoji(run.font_id, &properties.primary_family_name, character) {
                continue;
            }
            let fallback = properties
                .fallback_chain
                .iter()
                .find(|(font_id, family)| self.font_handles_emoji(*font_id, family, character))
                .cloned()
                .or_else(|| self.find_color_emoji_font(character));
            if let Some((font_id, family)) = fallback {
                let start = run_start + offset;
                attrs_list.add_span(
                    start..start + grapheme.len(),
                    &self.fallback_attributes(properties, font_id, &family),
                );
            }
        }
    }

    fn trim_shaped_words(&mut self, text_len: usize) {
        self.shaped_text_len += text_len;
        if text_len > SHAPED_TEXT_BEFORE_TRIM {
            self.clear_shaped_words();
        } else if self.shaped_text_len > SHAPED_TEXT_BEFORE_TRIM {
            self.font_system.shape_run_cache.trim(0);
            self.shaped_text_len = 0;
        }
    }

    fn clear_shaped_words(&mut self) {
        self.font_system.shape_run_cache = Default::default();
        self.shaped_text_len = 0;
    }

    fn promote_system_face(&mut self, id: cosmic_text::fontdb::ID) -> bool {
        if self.promoted_system_faces.contains_key(&id) {
            return false;
        }
        let Some(source) = self.system_db.face(id).map(|face| face.source.clone()) else {
            return false;
        };
        let same_source_faces: SmallVec<[(cosmic_text::fontdb::ID, u32); 4]> = match &source {
            cosmic_text::fontdb::Source::File(path)
            | cosmic_text::fontdb::Source::SharedFile(path, _) => self
                .system_db
                .faces()
                .filter_map(|face| {
                    matches!(
                        &face.source,
                        cosmic_text::fontdb::Source::File(other)
                            | cosmic_text::fontdb::Source::SharedFile(other, _)
                            if other == path
                    )
                    .then_some((face.id, face.index))
                })
                .collect(),
            cosmic_text::fontdb::Source::Binary(data) => self
                .system_db
                .faces()
                .filter_map(|face| {
                    matches!(
                        &face.source,
                        cosmic_text::fontdb::Source::Binary(other) if Arc::ptr_eq(other, data)
                    )
                    .then_some((face.id, face.index))
                })
                .collect(),
        };
        let promoted_ids = self.font_system.db_mut().load_font_source(source);
        for (system_id, face_index) in same_source_faces {
            let matched = promoted_ids
                .iter()
                .copied()
                .find(|promoted_id| {
                    self.font_system
                        .db()
                        .face(*promoted_id)
                        .is_some_and(|face| face.index == face_index)
                })
                .or_else(|| promoted_ids.first().copied());
            self.promoted_system_faces.insert(system_id, matched);
        }
        if promoted_ids.is_empty() {
            return false;
        }
        self.clear_shaped_words();
        true
    }

    fn promote_system_family(&mut self, name: &str) {
        if self.system_db.is_empty() || self.promoted_system_families.contains(name) {
            return;
        }
        let ids: SmallVec<[cosmic_text::fontdb::ID; 4]> = self
            .system_db
            .faces()
            .filter(|face| {
                !self.promoted_system_faces.contains_key(&face.id)
                    && face.families.iter().any(|(family, _)| family == name)
            })
            .map(|face| face.id)
            .collect();
        for id in ids {
            self.promote_system_face(id);
        }
        self.promoted_system_families.insert(name.to_owned());
    }

    fn promote_system_family_ignore_ascii_case(&mut self, name: &str) {
        if self.system_db.is_empty() {
            return;
        }
        let ids: SmallVec<[cosmic_text::fontdb::ID; 4]> = self
            .system_db
            .faces()
            .filter(|face| {
                !self.promoted_system_faces.contains_key(&face.id)
                    && face
                        .families
                        .iter()
                        .any(|(family, _)| family.eq_ignore_ascii_case(name))
            })
            .map(|face| face.id)
            .collect();
        for id in ids {
            self.promote_system_face(id);
        }
    }

    fn ensure_default_system_font_promoted(&mut self) {
        if self.system_db.is_empty() {
            return;
        }
        let sans_serif = self
            .font_system
            .db()
            .family_name(&Family::SansSerif)
            .to_owned();
        self.promote_system_family(&sans_serif);
        if self.font_system.db().is_empty() {
            let first_id = self.system_db.faces().next().map(|face| face.id);
            if let Some(first_id) = first_id {
                self.promote_system_face(first_id);
            }
        }
    }

    fn system_face_matches_weight_and_char(
        &mut self,
        id: cosmic_text::fontdb::ID,
        weight: Weight,
        character: char,
        require_weight_match: bool,
    ) -> bool {
        let Some(face_weight) = self.system_db.face(id).map(|face| face.weight) else {
            return false;
        };
        let system_db = &self.system_db;
        let coverage = self.system_face_coverage.entry(id).or_insert_with(|| {
            system_db
                .with_face_data(id, SystemFaceCoverage::from_face_data)
                .unwrap_or_default()
        });
        if require_weight_match
            && face_weight != weight
            && !weight_in_axis(coverage.weight_axis, weight)
        {
            return false;
        }
        coverage.contains(character)
    }

    fn promote_system_fallback_in_family(
        &mut self,
        family_name: &str,
        character: char,
        weight: Weight,
        style: Style,
        stretch: Stretch,
        current_active_face: Option<cosmic_text::fontdb::ID>,
        excluded_sources: &[ExcludedFace],
    ) -> Option<SystemFallbackOutcome> {
        let active_db = self.font_system.db();
        let mut best_active_rank = None;
        if let Some(active_id) = current_active_face
            && let Some(face) = active_db.face(active_id)
            && !is_excluded_face(face, excluded_sources)
            && face_has_family(face, family_name)
            && db_face_matches_weight(active_db, active_id, weight)
        {
            best_active_rank = Some(system_face_rank(face, weight, style, stretch));
        } else {
            let mut active_candidates: SmallVec<[cosmic_text::fontdb::ID; 4]> = active_db
                .faces()
                .filter(|face| {
                    !is_excluded_face(face, excluded_sources) && face_has_family(face, family_name)
                })
                .map(|face| face.id)
                .collect();
            active_candidates.sort_by_key(|&id| {
                system_face_sort_key(active_db.face(id).unwrap(), weight, style, stretch)
            });
            for id in active_candidates {
                if db_face_matches_weight_and_char(active_db, id, weight, character, true) {
                    best_active_rank = Some(system_face_rank(
                        active_db.face(id).unwrap(),
                        weight,
                        style,
                        stretch,
                    ));
                    break;
                }
            }
        }

        let mut system_candidates: SmallVec<[cosmic_text::fontdb::ID; 4]> = self
            .system_db
            .faces()
            .filter(|face| {
                !self.promoted_system_faces.contains_key(&face.id)
                    && !is_excluded_face(face, excluded_sources)
                    && face_has_family(face, family_name)
                    && best_active_rank
                        .is_none_or(|rank| system_face_rank(face, weight, style, stretch) < rank)
            })
            .map(|face| face.id)
            .collect();
        system_candidates.sort_by_key(|&id| {
            system_face_sort_key(self.system_db.face(id).unwrap(), weight, style, stretch)
        });
        for id in system_candidates {
            if self.system_face_matches_weight_and_char(id, weight, character, true) {
                return Some(if self.promote_system_face(id) {
                    SystemFallbackOutcome::Promoted
                } else {
                    SystemFallbackOutcome::Covered
                });
            }
        }

        best_active_rank.map(|_| SystemFallbackOutcome::Covered)
    }

    #[allow(clippy::too_many_arguments)]
    fn promote_system_fallback_for_char(
        &mut self,
        character: char,
        scripts: &[Script],
        weight: Weight,
        style: Style,
        stretch: Stretch,
        current_active_face: Option<cosmic_text::fontdb::ID>,
        excluded_sources: &[ExcludedFace],
    ) -> SystemFallbackOutcome {
        let fallback = PlatformFallback;
        let locale = self.font_system.locale().to_owned();

        for &script in scripts {
            for &family_name in fallback.script_fallback(script, &locale) {
                if let Some(outcome) = self.promote_system_fallback_in_family(
                    family_name,
                    character,
                    weight,
                    style,
                    stretch,
                    current_active_face,
                    excluded_sources,
                ) {
                    return outcome;
                }
            }
        }

        for &family_name in fallback.common_fallback() {
            if let Some(outcome) = self.promote_system_fallback_in_family(
                family_name,
                character,
                weight,
                style,
                stretch,
                current_active_face,
                excluded_sources,
            ) {
                return outcome;
            }
        }

        let forbidden = fallback.forbidden_fallback();
        let current_rank = current_active_face.and_then(|active_id| {
            let face = self.font_system.db().face(active_id)?;
            (!face_in_any_family(face, forbidden))
                .then(|| system_face_rank(face, weight, style, stretch))
        });

        let mut other_candidates: Vec<cosmic_text::fontdb::ID> = self
            .system_db
            .faces()
            .filter(|face| {
                !self.promoted_system_faces.contains_key(&face.id)
                    && !is_excluded_face(face, excluded_sources)
                    && !face_in_any_family(face, forbidden)
                    && current_rank
                        .is_none_or(|rank| system_face_rank(face, weight, style, stretch) < rank)
            })
            .map(|face| face.id)
            .collect();
        other_candidates.sort_by_key(|&id| {
            system_face_sort_key(self.system_db.face(id).unwrap(), weight, style, stretch)
        });

        for id in other_candidates {
            if self.system_face_matches_weight_and_char(id, weight, character, false) {
                return if self.promote_system_face(id) {
                    SystemFallbackOutcome::Promoted
                } else {
                    SystemFallbackOutcome::Covered
                };
            }
        }

        if current_active_face.is_none() && excluded_sources.is_empty() {
            SystemFallbackOutcome::Uncovered
        } else {
            SystemFallbackOutcome::Covered
        }
    }

    fn promote_missing_system_fallbacks(
        &mut self,
        text: &str,
        covered_len: usize,
        attrs_list: &AttrsList,
        line: &ShapeLine,
    ) -> bool {
        if self.system_db.is_empty() {
            return false;
        }

        let mut word_scripts = SmallVec::<[Script; 4]>::new();
        for span in &line.spans {
            for word in &span.words {
                let mut needs_check = false;
                for glyph in &word.glyphs {
                    if glyph.glyph_id == 0 || glyph.start >= covered_len {
                        needs_check = true;
                        break;
                    }
                    let expected_font_id = span_font_id(glyph.metadata);
                    if self
                        .loaded_fonts
                        .get(expected_font_id.0)
                        .is_none_or(|loaded| loaded.font.id() != glyph.font_id)
                    {
                        needs_check = true;
                        break;
                    }
                }
                if !needs_check {
                    continue;
                }

                let mut word_scripts_computed = false;
                let mut collect_word_scripts = |scripts: &mut SmallVec<[Script; 4]>| {
                    if word_scripts_computed {
                        return;
                    }
                    word_scripts_computed = true;
                    scripts.clear();
                    for g in &word.glyphs {
                        if let Some(cluster) = text.get(g.start..g.end) {
                            for ch in cluster.chars() {
                                match ch.script() {
                                    Script::Common
                                    | Script::Inherited
                                    | Script::Latin
                                    | Script::Unknown => {}
                                    script if !scripts.contains(&script) => {
                                        scripts.push(script);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                };

                for glyph in &word.glyphs {
                    let expected_font_id =
                        (glyph.start < covered_len).then(|| span_font_id(glyph.metadata));
                    if glyph.glyph_id != 0 {
                        if let Some(id) = expected_font_id {
                            if self
                                .loaded_fonts
                                .get(id.0)
                                .is_some_and(|loaded| loaded.font.id() == glyph.font_id)
                            {
                                continue;
                            }
                        } else {
                            let sans_serif = self.font_system.db().family_name(&Family::SansSerif);
                            if self
                                .font_system
                                .db()
                                .face(glyph.font_id)
                                .is_some_and(|face| face_has_family(face, sans_serif))
                            {
                                continue;
                            }
                        }
                    }

                    let Some(cluster) = text.get(glyph.start..glyph.end) else {
                        continue;
                    };
                    let mut span_attrs = None;
                    let current_active_face = (glyph.glyph_id != 0).then_some(glyph.font_id);

                    for ch in cluster.chars() {
                        if is_ignorable_fallback_char(ch)
                            || self.uncovered_system_chars.contains(&ch)
                        {
                            continue;
                        }
                        let (weight, style, stretch) = *span_attrs.get_or_insert_with(|| {
                            let attrs = attrs_list.get_span(glyph.start);
                            (attrs.weight, attrs.style, attrs.stretch)
                        });
                        let probe_script = match ch.script() {
                            Script::Common
                            | Script::Inherited
                            | Script::Latin
                            | Script::Unknown => {
                                collect_word_scripts(&mut word_scripts);
                                word_scripts.first().copied()
                            }
                            script => Some(script),
                        };
                        let probe_key = SystemFallbackProbeKey {
                            character: ch,
                            script: probe_script,
                            weight: weight.0,
                            style,
                            stretch,
                        };
                        if self.probed_system_fallbacks.contains(&probe_key) {
                            continue;
                        }
                        if expected_font_id
                            .is_some_and(|id| charmap_covers(&self.loaded_fonts, id, ch))
                        {
                            continue;
                        }
                        collect_word_scripts(&mut word_scripts);

                        let outcome = self.promote_system_fallback_for_char(
                            ch,
                            &word_scripts,
                            weight,
                            style,
                            stretch,
                            current_active_face,
                            &[],
                        );
                        self.probed_system_fallbacks.insert(probe_key);
                        match outcome {
                            SystemFallbackOutcome::Promoted => return true,
                            SystemFallbackOutcome::Covered => {}
                            SystemFallbackOutcome::Uncovered => {
                                self.uncovered_system_chars.insert(ch);
                            }
                        }
                    }
                }
            }
        }

        false
    }

    fn missing_glyphs(
        &self,
        text: &str,
        font_runs: &[FontRun],
        missing_text_indices: impl IntoIterator<Item = usize>,
    ) -> Vec<MissingGlyph> {
        MissingGlyph::for_text_indices(text, font_runs, missing_text_indices, |font_id| {
            self.fallback_font_class(font_id)
        })
    }

    fn fallback_font_class(&self, font_id: FontId) -> FallbackFontClass {
        self.loaded_font(font_id).face_info.fallback_class()
    }
}

/// Whether a font family is named after emoji, such as Noto Color Emoji, Twemoji and OpenMoji.
fn is_emoji_family(family: &str) -> bool {
    family.contains("moji") || family.contains("Moji")
}

/// Whether `grapheme` is shown as an emoji rather than as text:
/// <https://www.unicode.org/reports/tr51/#Presentation_Style>.
fn has_emoji_presentation(grapheme: &str) -> bool {
    grapheme.contains(asks_for_emoji) && !grapheme.contains('\u{fe0e}')
}

/// Whether `character` is an emoji by default, or U+FE0F, which turns others into one.
fn asks_for_emoji(character: char) -> bool {
    match character {
        '\u{fe0f}' => true,
        // No emoji by default comes before U+231A, so most text needs no lookup.
        '\u{231a}'.. => matches!(
            character.emoji_status(),
            EmojiStatus::EmojiPresentation
                | EmojiStatus::EmojiPresentationAndModifierBase
                | EmojiStatus::EmojiPresentationAndEmojiComponent
                | EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
        ),
        _ => false,
    }
}

fn span_metadata(font_id: FontId, right_to_left: bool) -> usize {
    font_id.0 << 1 | usize::from(right_to_left)
}

fn span_font_id(metadata: usize) -> FontId {
    FontId(metadata >> 1)
}

/// Records the direction of right-to-left text in its attributes. The shaped word cache of
/// cosmic-text is keyed by text and attributes but not by direction, while mirrored characters
/// such as brackets have different glyphs in each.
///
/// Font runs cover the text up to `covered_len`. The rest keeps its default attributes, since a
/// span of its own could split a word that starts in the last run. Returns whether the line must
/// not share shaped words with other lines, because its attributes do not fully tell direction.
fn mark_right_to_left_spans(text: &str, covered_len: usize, attrs_list: &mut AttrsList) -> bool {
    use unicode_bidi::BidiClass::{AL, AN, LRE, LRO, R, RLE, RLI, RLO, WS};

    if text.is_ascii()
        || !text
            .chars()
            .any(|ch| matches!(unicode_bidi::bidi_class(ch), R | AL | AN | RLE | RLI | RLO))
    {
        return false;
    }

    let bidi = unicode_bidi::BidiInfo::new(text, None);
    let has_override = bidi
        .original_classes
        .iter()
        .any(|class| matches!(class, LRE | LRO | RLE | RLO));
    let is_isolated = has_override || covered_len < text.len();
    let levels = shaped_levels(&bidi);
    let mut marked = Vec::new();
    let mut spans = attrs_list.spans_iter().peekable();
    let mut end = 0;
    for run in levels.chunk_by(|a, b| a.is_rtl() == b.is_rtl()) {
        let start = end;
        end += run.len();
        // Without overrides, words of right-to-left letters are never shaped left to right.
        let is_unambiguous = !is_isolated
            && bidi.original_classes[start..end]
                .iter()
                .all(|class| matches!(class, R | AL | WS));
        if run[0].is_ltr() || is_unambiguous {
            continue;
        }

        // Оба набора диапазонов упорядочены по смещению в тексте. Один шрифт
        // может покрывать несколько RTL-фрагментов, разделённых LTR-текстом.
        while let Some(&(span, attrs)) = spans.peek() {
            if span.start >= end {
                break;
            }
            let range = span.start.max(start)..span.end.min(end);
            if !range.is_empty() {
                let mut attrs = attrs.clone();
                attrs.metadata = span_metadata(span_font_id(attrs.metadata), true);
                marked.push((range, attrs));
            }
            if span.end > end {
                break;
            }
            spans.next();
        }
    }
    drop(spans);
    for (range, attrs) in marked {
        attrs_list.add_span(range, &attrs.as_attrs());
    }
    is_isolated
}

/// The bidi levels cosmic-text shapes a line with, which differ from `BidiInfo::reordered_levels`
/// in how they treat boundary neutrals.
fn shaped_levels(bidi: &unicode_bidi::BidiInfo) -> Vec<unicode_bidi::Level> {
    use unicode_bidi::BidiClass::{B, BN, FSI, LRE, LRI, LRO, PDF, PDI, RLE, RLI, RLO, S, WS};

    let mut levels = bidi.levels.clone();
    for paragraph in &bidi.paragraphs {
        let mut reset_from = Some(paragraph.range.start);
        for (offset, ch) in bidi.text[paragraph.range.clone()].char_indices() {
            let index = paragraph.range.start + offset;
            match bidi.original_classes[index] {
                RLE | LRE | RLO | LRO | PDF | BN => {}
                B | S => {
                    let from = reset_from.take().unwrap_or(index);
                    levels[from..index + ch.len_utf8()].fill(paragraph.level);
                }
                WS | FSI | LRI | RLI | PDI => {
                    reset_from.get_or_insert(index);
                }
                _ => reset_from = None,
            }
        }
        if let Some(from) = reset_from {
            levels[from..paragraph.range.end].fill(paragraph.level);
        }
    }
    levels
}

#[inline(always)]
fn is_paragraph_separator(character: char) -> bool {
    unicode_bidi::bidi_class(character) == unicode_bidi::BidiClass::B
}

fn contains_paragraph_separator(text: &str) -> bool {
    if text
        .bytes()
        .any(|byte| matches!(byte, b'\n' | b'\r' | 0x1c | 0x1d | 0x1e))
    {
        return true;
    }

    !text.is_ascii() && text.chars().any(is_paragraph_separator)
}

fn take_font_runs(
    runs: &mut Peekable<impl Iterator<Item = FontRun>>,
    mut len: usize,
) -> SmallVec<[FontRun; 4]> {
    let mut clipped = SmallVec::new();
    while len > 0
        && let Some(run) = runs.peek_mut()
    {
        let taken = run.len.min(len);
        if taken > 0 {
            clipped.push(FontRun {
                len: taken,
                font_id: run.font_id,
            });
            len -= taken;
            run.len -= taken;
        }
        if run.len == 0 {
            runs.next();
        }
    }
    clipped
}

#[cfg(feature = "font-kit")]
fn find_best_match(
    font: &Font,
    candidates: &[FontId],
    state: &CosmicTextSystemState,
) -> Result<usize> {
    let candidate_properties = candidates
        .iter()
        .map(|font_id| {
            let loaded = state.loaded_font(*font_id);
            let face_info = state
                .font_system
                .db()
                .face(loaded.font.id())
                .context("font face not found in database")?;
            let mut properties = face_info_into_properties(face_info);
            properties.weight = font_kit::properties::Weight(loaded.weight.0.into());
            Ok(properties)
        })
        .collect::<Result<SmallVec<[_; 4]>>>()?;

    let ix =
        font_kit::matching::find_best_match(&candidate_properties, &font_into_properties(font))
            .context("requested font family contains no font matching the other parameters")?;

    Ok(ix)
}

#[cfg(not(feature = "font-kit"))]
fn find_best_match(
    font: &Font,
    candidates: &[FontId],
    state: &CosmicTextSystemState,
) -> Result<usize> {
    if candidates.is_empty() {
        anyhow::bail!("requested font family contains no font matching the other parameters");
    }
    if candidates.len() == 1 {
        return Ok(0);
    }

    let target_weight = cosmic_weight(font.weight).0;
    let target_italic = matches!(
        font.style,
        gpui::FontStyle::Italic | gpui::FontStyle::Oblique
    );

    let mut best_index = 0;
    let mut best_rank = None;

    for (index, font_id) in candidates.iter().enumerate() {
        let database_id = state.loaded_font(*font_id).font.id();
        let face_info = state
            .font_system
            .db()
            .face(database_id)
            .context("font face not found in database")?;

        let is_italic = matches!(
            face_info.style,
            cosmic_text::Style::Italic | cosmic_text::Style::Oblique
        );
        let weight = state.loaded_font(*font_id).weight;
        let rank = (
            is_italic != target_italic,
            weight_rank(target_weight, weight.0),
        );

        if best_rank.is_none_or(|best_rank| rank < best_rank) {
            best_rank = Some(rank);
            best_index = index;
        }
    }

    Ok(best_index)
}

/// Where `weight` comes in the order CSS tries the weights of a family for `target`: the
/// lowest rank wins. <https://www.w3.org/TR/css-fonts-4/#font-style-matching>
#[cfg(not(feature = "font-kit"))]
fn weight_rank(target: u16, weight: u16) -> (u8, u16) {
    let pass = match target {
        400..=500 if (target..=500).contains(&weight) => 0,
        400..=500 if weight < target => 1,
        400..=500 => 2,
        ..400 => u8::from(weight > target),
        _ => u8::from(weight < target),
    };
    (pass, weight.abs_diff(target))
}

/// one contiguous slice of a `FontRun` that maps to a single slot. `slot` is
/// `None` for the primary font and `Some(ix)` for `fallback_chain[ix]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RunSpan {
    start: usize,
    end: usize,
    slot: Option<usize>,
    font_id: FontId,
}

/// walks `text[run_offset..run_offset + run_len]` and groups codepoints into
/// spans. inheriting codepoints stay in the current span so shaping clusters
/// like emoji zwj sequences and combining marks are not torn apart.
fn compute_run_spans(
    text: &str,
    run_offset: usize,
    run_len: usize,
    primary: FontId,
    fallback_chain: &[(FontId, SharedString)],
    covers: &impl Fn(FontId, char) -> bool,
) -> SmallVec<[RunSpan; 4]> {
    let mut spans = SmallVec::new();
    let run_end = run_offset + run_len;
    if run_end <= run_offset {
        return spans;
    }
    if fallback_chain.is_empty() {
        spans.push(RunSpan {
            start: run_offset,
            end: run_end,
            slot: None,
            font_id: primary,
        });
        return spans;
    }
    let run_text = &text[run_offset..run_end];
    let mut span_start = run_offset;
    let mut span_slot: Option<usize> = None;
    let mut span_font_id = primary;
    let mut ascii_checked = 0u128;
    let mut ascii_primary = 0u128;
    let mut visit = |abs: usize, ch: char| {
        let next_slot = if ch.is_ascii() {
            let bit = 1u128 << (ch as u8);
            if ascii_checked & bit == 0 {
                ascii_checked |= bit;
                if covers(primary, ch) {
                    ascii_primary |= bit;
                }
            }
            if ascii_primary & bit != 0 {
                None
            } else {
                pick_fallback_slot(ch, span_slot, fallback_chain, covers)
            }
        } else {
            pick_covering_slot(ch, span_slot, primary, fallback_chain, covers)
        };
        if next_slot == span_slot {
            return;
        }
        if abs > span_start {
            spans.push(RunSpan {
                start: span_start,
                end: abs,
                slot: span_slot,
                font_id: span_font_id,
            });
        }
        span_start = abs;
        span_slot = next_slot;
        span_font_id = slot_font_id(next_slot, primary, fallback_chain);
    };
    if run_text.is_ascii() {
        let bytes = run_text.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            visit(run_offset + i, b as char);
            if b == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                i += 2;
            } else {
                i += 1;
            }
        }
    } else {
        for (grapheme_idx, grapheme) in run_text.grapheme_indices(true) {
            let ch = grapheme.chars().next().unwrap_or('\0');
            visit(run_offset + grapheme_idx, ch);
        }
    }
    if span_start < run_end {
        spans.push(RunSpan {
            start: span_start,
            end: run_end,
            slot: span_slot,
            font_id: span_font_id,
        });
    }
    spans
}

fn slot_font_id(
    slot: Option<usize>,
    primary: FontId,
    fallback_chain: &[(FontId, SharedString)],
) -> FontId {
    match slot {
        None => primary,
        Some(ix) => fallback_chain[ix].0,
    }
}

fn pick_fallback_slot(
    ch: char,
    current: Option<usize>,
    fallback_chain: &[(FontId, SharedString)],
    covers: &impl Fn(FontId, char) -> bool,
) -> Option<usize> {
    if let Some(ix) = current
        && covers(fallback_chain[ix].0, ch)
    {
        return Some(ix);
    }

    fallback_chain
        .iter()
        .position(|(fb_id, _)| covers(*fb_id, ch))
}

fn pick_covering_slot(
    ch: char,
    current: Option<usize>,
    primary: FontId,
    fallback_chain: &[(FontId, SharedString)],
    covers: &impl Fn(FontId, char) -> bool,
) -> Option<usize> {
    if covers(primary, ch) {
        return None;
    }
    pick_fallback_slot(ch, current, fallback_chain, covers)
}

fn charmap_covers(loaded_fonts: &[LoadedFont], id: FontId, ch: char) -> bool {
    loaded_fonts
        .get(id.0)
        .is_some_and(|LoadedFont { font, charmap, .. }| {
            charmap.is_some_and(|charmap| charmap.map(font, ch).is_some())
        })
}

fn cosmic_font_features(features: &FontFeatures) -> CosmicFontFeatures {
    let mut result = CosmicFontFeatures::new();
    for &(tag, value) in features.tag_value_list() {
        result.set(cosmic_text::FeatureTag::new(&tag.to_bytes()), value);
    }
    result
}

#[cfg(feature = "font-kit")]
fn font_into_properties(font: &gpui::Font) -> font_kit::properties::Properties {
    font_kit::properties::Properties {
        style: match font.style {
            gpui::FontStyle::Normal => font_kit::properties::Style::Normal,
            gpui::FontStyle::Italic => font_kit::properties::Style::Italic,
            gpui::FontStyle::Oblique => font_kit::properties::Style::Oblique,
        },
        weight: font_kit::properties::Weight(font.weight.0),
        stretch: Default::default(),
    }
}

#[cfg(feature = "font-kit")]
fn face_info_into_properties(
    face_info: &cosmic_text::fontdb::FaceInfo,
) -> font_kit::properties::Properties {
    font_kit::properties::Properties {
        style: match face_info.style {
            cosmic_text::Style::Normal => font_kit::properties::Style::Normal,
            cosmic_text::Style::Italic => font_kit::properties::Style::Italic,
            cosmic_text::Style::Oblique => font_kit::properties::Style::Oblique,
        },
        weight: font_kit::properties::Weight(face_info.weight.0.into()),
        stretch: match face_info.stretch {
            cosmic_text::Stretch::Condensed => font_kit::properties::Stretch::CONDENSED,
            cosmic_text::Stretch::Expanded => font_kit::properties::Stretch::EXPANDED,
            cosmic_text::Stretch::ExtraCondensed => font_kit::properties::Stretch::EXTRA_CONDENSED,
            cosmic_text::Stretch::ExtraExpanded => font_kit::properties::Stretch::EXTRA_EXPANDED,
            cosmic_text::Stretch::Normal => font_kit::properties::Stretch::NORMAL,
            cosmic_text::Stretch::SemiCondensed => font_kit::properties::Stretch::SEMI_CONDENSED,
            cosmic_text::Stretch::SemiExpanded => font_kit::properties::Stretch::SEMI_EXPANDED,
            cosmic_text::Stretch::UltraCondensed => font_kit::properties::Stretch::ULTRA_CONDENSED,
            cosmic_text::Stretch::UltraExpanded => font_kit::properties::Stretch::ULTRA_EXPANDED,
        },
    }
}

/// The glyphs swash draws in color: it draws `COLR` version 0 layers but not version 1 paint
/// graphs (<https://github.com/dfrg/swash/issues/21>), so a glyph with only a paint graph is drawn
/// from its outline, in the text color.
const COLOR_GLYPH_SUPPORT: ColorGlyphSupport = ColorGlyphSupport {
    colr: ColrSupport::Layers,
    bitmaps: ColorBitmapSupport::Drawn,
};

/// The `cmap` subtable a face maps characters to glyphs with: the one HarfRust shapes with.
///
/// Swash's charmap reads only formats 4 and 12, so it maps nothing in a face whose only
/// Unicode subtable is format 13, as in last-resort fonts that draw every character as one
/// glyph. See <https://github.com/dfrg/swash/issues/162>.
///
/// Skrifa's `Charmap` reads format 13 from version 0.50, but cosmic-text 0.19, and its main
/// branch, allow Skrifa 0.40 to 0.44. Once cosmic-text allows 0.50, replace this type with
/// Skrifa's `Charmap`.
#[derive(Clone, Copy, Debug)]
struct Charmap {
    subtable_start: usize,
    subtable_end: usize,
    encoding: CmapEncoding,
}

/// How a `cmap` subtable encodes characters.
#[derive(Clone, Copy, Debug)]
enum CmapEncoding {
    Unicode,
    /// A symbol font's subtable, which maps U+0000..=U+00FF at U+F000..=U+F0FF.
    Symbol,
}

impl Charmap {
    /// The subtable HarfRust picks for the face at `face_index` of `data`. Faces whose only
    /// subtable is a Mac Roman one map no characters.
    fn of(data: &[u8], face_index: u32) -> Option<Self> {
        let font = FontRef::from_index(data, face_index).ok()?;
        let (_, record, subtable) = font.cmap().ok()?.best_subtable()?;
        let encoding = match record.platform_id() {
            PlatformId::Macintosh => return None,
            _ if record.is_symbol() => CmapEncoding::Symbol,
            _ => CmapEncoding::Unicode,
        };
        let bytes = subtable.offset_data().as_bytes();
        let subtable_start = bytes.as_ptr().addr() - data.as_ptr().addr();
        Some(Self {
            subtable_start,
            subtable_end: subtable_start + bytes.len(),
            encoding,
        })
    }

    /// The glyph `font` draws `character` with, if the subtable maps it.
    fn map(self, font: &CosmicTextFont, character: char) -> Option<GlyphId> {
        self.map_data(font.data(), character)
    }

    fn map_data(self, data: &[u8], character: char) -> Option<GlyphId> {
        let bytes = data.get(self.subtable_start..self.subtable_end)?;
        let subtable = CmapSubtable::read(bytes.into()).ok()?;
        let code_point = u32::from(character);
        let glyph_id = subtable
            .map_codepoint(code_point)
            .or_else(|| match self.encoding {
                CmapEncoding::Symbol if code_point <= 0xFF => {
                    subtable.map_codepoint(0xF000 + code_point)
                }
                CmapEncoding::Symbol | CmapEncoding::Unicode => None,
            })?
            .to_u32();
        (glyph_id != 0).then_some(GlyphId(glyph_id))
    }
}

struct SystemFaceCoverage {
    weight_axis: Option<(f32, f32)>,
    encoding: CmapEncoding,
    ranges: Box<[(u32, u32)]>,
}

impl Default for SystemFaceCoverage {
    fn default() -> Self {
        Self {
            weight_axis: None,
            encoding: CmapEncoding::Unicode,
            ranges: Box::new([]),
        }
    }
}

impl SystemFaceCoverage {
    fn from_face_data(data: &[u8], face_index: u32) -> Self {
        let weight_axis = font_weight_axis(data, face_index);
        let Some(charmap) = Charmap::of(data, face_index) else {
            return Self {
                weight_axis,
                ..Self::default()
            };
        };
        let mut ranges: Vec<(u32, u32)> = Vec::new();
        let mut sorted = true;
        let mut push_range = |start: u32, end: u32| {
            if start > end {
                return;
            }
            if let Some(last) = ranges.last_mut() {
                if start < last.0 {
                    sorted = false;
                    ranges.push((start, end));
                } else if start <= last.1.saturating_add(1) {
                    last.1 = last.1.max(end);
                } else {
                    ranges.push((start, end));
                }
            } else {
                ranges.push((start, end));
            }
        };
        if let Some(bytes) = data.get(charmap.subtable_start..charmap.subtable_end)
            && let std::result::Result::Ok(subtable) = CmapSubtable::read(bytes.into())
        {
            match subtable {
                CmapSubtable::Format0(table) => {
                    for (cp, &glyph_id) in table.glyph_id_array().iter().enumerate() {
                        if glyph_id != 0 {
                            push_range(cp as u32, cp as u32);
                        }
                    }
                }
                CmapSubtable::Format12(table) => {
                    for group in table.groups() {
                        let mut start = group.start_char_code();
                        let end = group.end_char_code();
                        if group.start_glyph_id() == 0 {
                            start = start.saturating_add(1);
                        }
                        push_range(start, end);
                    }
                }
                CmapSubtable::Format13(table) => {
                    for group in table.groups() {
                        if group.glyph_id() != 0 {
                            push_range(group.start_char_code(), group.end_char_code());
                        }
                    }
                }
                other => {
                    for (cp, glyph_id) in other.iter() {
                        if glyph_id.to_u32() != 0 {
                            push_range(cp, cp);
                        }
                    }
                }
            }
        }
        if !sorted {
            ranges.sort_unstable();
            let mut merged: Vec<(u32, u32)> = Vec::with_capacity(ranges.len());
            for (start, end) in ranges {
                if let Some(last) = merged.last_mut()
                    && start <= last.1.saturating_add(1)
                {
                    last.1 = last.1.max(end);
                } else {
                    merged.push((start, end));
                }
            }
            ranges = merged;
        }
        Self {
            weight_axis,
            encoding: charmap.encoding,
            ranges: ranges.into_boxed_slice(),
        }
    }

    fn contains(&self, character: char) -> bool {
        let cp = u32::from(character);
        let has = |target: u32| {
            let idx = self.ranges.partition_point(|&(start, _)| start <= target);
            idx > 0 && target <= self.ranges[idx - 1].1
        };
        has(cp) || (matches!(self.encoding, CmapEncoding::Symbol) && cp <= 0xFF && has(0xF000 + cp))
    }
}

fn is_ignorable_fallback_char(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
            '\u{200B}'..='\u{200F}'
                | '\u{202A}'..='\u{202E}'
                | '\u{2060}'..='\u{206F}'
                | '\u{FE00}'..='\u{FE0F}'
                | '\u{FEFF}'
                | '\u{E0100}'..='\u{E01EF}'
        )
}

fn is_excluded_face(
    face: &cosmic_text::fontdb::FaceInfo,
    excluded_sources: &[ExcludedFace],
) -> bool {
    excluded_sources
        .iter()
        .any(|excluded| excluded.matches(face))
}

fn face_has_family(face: &cosmic_text::fontdb::FaceInfo, family_name: &str) -> bool {
    face.families.iter().any(|(name, _)| name == family_name)
}

fn face_in_any_family(face: &cosmic_text::fontdb::FaceInfo, families: &[&str]) -> bool {
    families
        .iter()
        .any(|family_name| face_has_family(face, family_name))
}

fn system_face_rank(
    face: &cosmic_text::fontdb::FaceInfo,
    weight: Weight,
    style: Style,
    stretch: Stretch,
) -> (bool, u16, u16, u8, u16, u16) {
    let not_emoji = !face.post_script_name.contains("Emoji");
    let font_weight_diff = weight.0.abs_diff(face.weight.0);
    let font_stretch_diff = stretch.to_number().abs_diff(face.stretch.to_number());
    let font_style_diff = match (style, face.style) {
        (Style::Normal, Style::Normal)
        | (Style::Italic, Style::Italic)
        | (Style::Oblique, Style::Oblique) => 0,
        (Style::Italic, Style::Oblique) | (Style::Oblique, Style::Italic) => 1,
        (Style::Normal, Style::Italic)
        | (Style::Normal, Style::Oblique)
        | (Style::Italic, Style::Normal)
        | (Style::Oblique, Style::Normal) => 2,
    };
    (
        not_emoji,
        font_weight_diff,
        font_stretch_diff,
        font_style_diff,
        face.weight.0,
        face.stretch.to_number(),
    )
}

fn system_face_sort_key(
    face: &cosmic_text::fontdb::FaceInfo,
    weight: Weight,
    style: Style,
    stretch: Stretch,
) -> (bool, u16, u16, u8, u16, u16, cosmic_text::fontdb::ID) {
    let (not_emoji, weight_diff, stretch_diff, style_diff, face_weight, face_stretch) =
        system_face_rank(face, weight, style, stretch);
    (
        not_emoji,
        weight_diff,
        stretch_diff,
        style_diff,
        face_weight,
        face_stretch,
        face.id,
    )
}

fn font_weight_axis(data: &[u8], face_index: u32) -> Option<(f32, f32)> {
    let font_ref = FontRef::from_index(data, face_index).ok()?;
    let axis = font_ref.axes().get_by_tag(SkrifaTag::new(b"wght"))?;
    Some((axis.min_value(), axis.max_value()))
}

fn weight_in_axis(axis: Option<(f32, f32)>, weight: Weight) -> bool {
    let w = f32::from(weight.0);
    axis.is_some_and(|(min, max)| w >= min && w <= max)
}

fn db_face_matches_weight(
    db: &cosmic_text::fontdb::Database,
    id: cosmic_text::fontdb::ID,
    weight: Weight,
) -> bool {
    let Some(face) = db.face(id) else {
        return false;
    };
    face.weight == weight
        || db
            .with_face_data(id, |data, face_index| {
                weight_in_axis(font_weight_axis(data, face_index), weight)
            })
            .unwrap_or(false)
}

fn db_face_matches_weight_and_char(
    db: &cosmic_text::fontdb::Database,
    id: cosmic_text::fontdb::ID,
    weight: Weight,
    character: char,
    require_weight_match: bool,
) -> bool {
    let Some(face) = db.face(id) else {
        return false;
    };
    let weight_exact = face.weight == weight;
    db.with_face_data(id, |data, face_index| {
        if require_weight_match
            && !weight_exact
            && !weight_in_axis(font_weight_axis(data, face_index), weight)
        {
            return false;
        }
        Charmap::of(data, face_index)
            .is_some_and(|charmap| charmap.map_data(data, character).is_some())
    })
    .unwrap_or(false)
}

fn charmap_of(db: &cosmic_text::fontdb::Database, id: cosmic_text::fontdb::ID) -> Option<Charmap> {
    db.with_face_data(id, Charmap::of).flatten()
}

fn font_face_info(db: &cosmic_text::fontdb::Database, id: cosmic_text::fontdb::ID) -> FontFaceInfo {
    db.with_face_data(id, |data, face_index| {
        FontFaceInfo::from_font_data(data, face_index, COLOR_GLYPH_SUPPORT)
    })
    .unwrap_or_default()
}

/// cosmic-text 0.19 appends runs in source order even though each RTL run
/// is shaped in visual order. Repair this before layout assigns positions.
/// Remove this workaround once we use a version of cosmic-text that fixes
/// <https://github.com/pop-os/cosmic-text/issues/564>.
fn order_runs_in_rtl_words(line: &mut ShapeLine) {
    for span in &mut line.spans {
        if !span.level.is_rtl() {
            continue;
        }
        for word in &mut span.words {
            // ShapeSpan reverses each word on RTL lines. Restore that order
            // across runs, keeping glyphs with the same cluster start together.
            if line.rtl {
                word.glyphs.sort_by_key(|glyph| glyph.start);
            } else {
                word.glyphs
                    .sort_by_key(|glyph| std::cmp::Reverse(glyph.start));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::{
        sync::mpsc,
        thread,
        time::{Duration, Instant},
    };

    #[test]
    fn all_font_names_tracks_available_families() -> Result<()> {
        let text_system = gpui::TextSystem::new(Arc::new(
            CosmicTextSystem::new_without_system_fonts("IBM Plex Sans"),
        ));
        assert!(text_system.all_font_names().is_empty());

        text_system.add_fonts(vec![Cow::Borrowed(include_bytes!(
            "../../../assets/fonts/lilex/Lilex-Regular.ttf"
        ))])?;
        assert_eq!(text_system.all_font_names(), ["Lilex"]);

        text_system.add_fonts(vec![
            Cow::Borrowed(IBM_PLEX),
            Cow::Borrowed(include_bytes!("../../../assets/fonts/lilex/Lilex-Bold.ttf")),
        ])?;
        assert_eq!(text_system.all_font_names(), ["IBM Plex Sans", "Lilex"]);
        Ok(())
    }

    fn fid(i: usize) -> FontId {
        FontId(i)
    }

    fn chain(ids: &[usize]) -> SmallVec<[(FontId, SharedString); 4]> {
        ids.iter()
            .map(|&i| (fid(i), SharedString::from(format!("fb{i}"))))
            .collect()
    }

    fn span(start: usize, end: usize, slot: Option<usize>, font_id: FontId) -> RunSpan {
        RunSpan {
            start,
            end,
            slot,
            font_id,
        }
    }

    const IBM_PLEX: &[u8] =
        include_bytes!("../../../assets/fonts/ibm-plex-sans/IBMPlexSans-Regular.ttf");
    const LILEX: &[u8] = include_bytes!("../../../assets/fonts/lilex/Lilex-Regular.ttf");
    const NOTO_HEBREW: &[u8] =
        include_bytes!("../../gpui_visual_tests/fonts/noto/NotoSansHebrew-Regular.ttf");

    #[test]
    fn generic_monospace_uses_an_available_monospace_family() -> Result<()> {
        let text_system = text_system()?;
        assert_eq!(
            text_system.generic_font_family(GenericFontFamily::Monospace),
            None
        );
        text_system.add_fonts(vec![Cow::Borrowed(LILEX)])?;
        assert_eq!(
            text_system.generic_font_family(GenericFontFamily::Monospace),
            Some("Lilex".into())
        );
        Ok(())
    }

    #[test]
    fn fallback_font_prefers_configured_faces_and_skips_exclusions() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        const FORMAT_13_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestFormat13.ttf");
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Borrowed(COLOR_FONT),
            Cow::Borrowed(LILEX),
            Cow::Borrowed(FORMAT_13_FONT),
        ])?;
        let primary = text_system.font_id(&Font {
            fallbacks: Some(FontFallbacks::from_fonts(vec![
                "GpuiTestFormat13".into(),
                "Lilex".into(),
            ])),
            ..gpui::font("GpuiTestColor")
        })?;
        let first = text_system.font_id(&gpui::font("GpuiTestFormat13"))?;
        let second = text_system.font_id(&gpui::font("Lilex"))?;
        assert_eq!(text_system.fallback_font(primary, 'b', &[]), Some(first));
        assert_eq!(
            text_system.fallback_font(primary, 'b', &[first]),
            Some(second)
        );
        assert_eq!(
            text_system.fallback_font(primary, 'b', &[first, second]),
            None
        );
        Ok(())
    }

    #[test]
    fn fallback_font_exports_the_selected_color_face() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![Cow::Borrowed(COLOR_FONT), Cow::Borrowed(LILEX)])?;
        let primary = text_system.font_id(&gpui::font("Lilex"))?;
        let fallback = text_system
            .fallback_font(primary, 'A', &[])
            .context("no color fallback")?;
        assert_ne!(primary, fallback);
        assert!(text_system.glyph_for_char(fallback, 'A').is_some());
        assert!(
            text_system
                .fallback_font(primary, 'A', &[fallback])
                .is_none()
        );
        assert!(text_system.font_data(fid(usize::MAX)).is_none());

        let FontData { data, index } = text_system.font_data(fallback).context("no font data")?;
        drop(text_system);
        assert_eq!(index, 0);
        assert_eq!((*data).as_ref(), COLOR_FONT);
        Ok(())
    }

    /// Replaces a font's family name with another one of the same length.
    fn rename_family(data: &[u8], from: &str, to: &str) -> Vec<u8> {
        let [from, to] = [from, to].map(|name| {
            let bytes = name.encode_utf16().flat_map(u16::to_be_bytes);
            bytes.collect::<Vec<_>>()
        });
        let mut data = data.to_vec();
        for start in 0..data.len() {
            if data[start..].starts_with(&from) {
                data[start..start + from.len()].copy_from_slice(&to);
            }
        }
        data
    }

    #[test]
    fn emoji_use_a_font_that_draws_them_in_color() -> Result<()> {
        // Its color glyph is "A", and U+FE0F asks for it.
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let text = "AA\u{fe0f}A";
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Borrowed(LILEX),
            Cow::Borrowed(COLOR_FONT),
            Cow::Owned(rename_family(LILEX, "Lilex", "Emoji")),
            Cow::Owned(rename_family(COLOR_FONT, "GpuiTestColor", "GpuiTestEmoji")),
        ])?;
        // Loaded as fallbacks first, the fonts would have a second ID.
        for family in text_system.all_font_names() {
            text_system.font_id(&gpui::font(family))?;
        }

        for (family, fallback, emoji_family) in [
            ("Lilex", Some("GpuiTestColor"), "GpuiTestColor"),
            ("Lilex", None, "GpuiTestEmoji"),
            // An emoji font without colors is an application's own choice.
            ("Emoji", None, "Emoji"),
            ("Lilex", Some("Emoji"), "Emoji"),
        ] {
            let emoji_font_id = text_system.font_id(&gpui::font(emoji_family))?;
            let font_id = text_system.font_id(&Font {
                fallbacks: fallback.map(|name| FontFallbacks::from_fonts(vec![name.into()])),
                ..gpui::font(family)
            })?;
            let run = FontRun {
                len: text.len(),
                font_id,
            };
            let layout = text_system.layout_line(text, gpui::px(16.), &[run]);
            let font_at = |index| {
                let mut runs = layout.runs.iter();
                runs.find(|run| run.glyphs.iter().any(|glyph| glyph.index == index))
                    .map(|run| run.font_id)
            };
            assert_eq!(
                [0, 1, 5].map(font_at),
                [Some(font_id), Some(emoji_font_id), Some(font_id)],
                "{family} with {fallback:?}"
            );
        }
        Ok(())
    }

    fn loaded_family_names(text_system: &CosmicTextSystem) -> Vec<String> {
        let state = text_system.0.read();
        state
            .loaded_fonts
            .iter()
            .filter_map(|loaded| {
                let face = state.font_system.db().face(loaded.font.id())?;
                Some(face.families.first()?.0.clone())
            })
            .collect()
    }

    fn run_family_at(
        text_system: &CosmicTextSystem,
        layout: &gpui::LineLayout,
        index: usize,
    ) -> Option<String> {
        let font_id = layout
            .runs
            .iter()
            .find(|run| run.glyphs.iter().any(|glyph| glyph.index == index))
            .map(|run| run.font_id)?;
        let state = text_system.0.read();
        let db_id = state.loaded_font(font_id).font.id();
        let face = state.font_system.db().face(db_id)?;
        Some(face.families.first()?.0.clone())
    }

    #[test]
    fn text_presentation_emoji_does_not_load_system_emoji_fonts() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Borrowed(LILEX),
            Cow::Owned(rename_family(COLOR_FONT, "GpuiTestColor", "GpuiTestEmoji")),
        ])?;
        let font_id = text_system.font_id(&gpui::font("Lilex"))?;
        let text = "😀\u{fe0e}";
        let run = FontRun {
            len: text.len(),
            font_id,
        };
        let _ = text_system.layout_line(text, gpui::px(16.), &[run]);

        let state = text_system.0.read();
        assert!(state.emoji_faces.is_none());
        drop(state);
        assert!(
            !loaded_family_names(&text_system)
                .iter()
                .any(|name| name == "GpuiTestEmoji")
        );
        Ok(())
    }

    #[test]
    fn primary_and_fallback_color_fonts_do_not_load_system_emoji_fonts() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Borrowed(LILEX),
            Cow::Borrowed(COLOR_FONT),
            Cow::Owned(rename_family(COLOR_FONT, "GpuiTestColor", "UnusedEmoji01")),
        ])?;

        let primary_color = text_system.font_id(&gpui::font("GpuiTestColor"))?;
        let text = "A\u{fe0f}";
        let _ = text_system.layout_line(
            text,
            gpui::px(16.),
            &[FontRun {
                len: text.len(),
                font_id: primary_color,
            }],
        );
        assert!(text_system.0.read().emoji_faces.is_none());
        assert!(
            !loaded_family_names(&text_system)
                .iter()
                .any(|name| name == "UnusedEmoji01")
        );

        let with_fallback = text_system.font_id(&Font {
            fallbacks: Some(FontFallbacks::from_fonts(vec!["GpuiTestColor".into()])),
            ..gpui::font("Lilex")
        })?;
        let layout = text_system.layout_line(
            text,
            gpui::px(16.),
            &[FontRun {
                len: text.len(),
                font_id: with_fallback,
            }],
        );
        assert_eq!(
            run_family_at(&text_system, &layout, 0).as_deref(),
            Some("GpuiTestColor")
        );
        assert!(text_system.0.read().emoji_faces.is_none());
        assert!(
            !loaded_family_names(&text_system)
                .iter()
                .any(|name| name == "UnusedEmoji01")
        );
        Ok(())
    }

    #[test]
    fn system_emoji_fallback_loads_only_until_first_color_match() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Borrowed(LILEX),
            Cow::Owned(rename_family(LILEX, "Lilex", "Emoji")),
            Cow::Owned(rename_family(COLOR_FONT, "GpuiTestColor", "FirstEmoji001")),
            Cow::Owned(rename_family(COLOR_FONT, "GpuiTestColor", "SecondEmoji02")),
        ])?;
        let font_id = text_system.font_id(&gpui::font("Lilex"))?;
        let text = "AA\u{fe0f}A";
        let layout = text_system.layout_line(
            text,
            gpui::px(16.),
            &[FontRun {
                len: text.len(),
                font_id,
            }],
        );

        assert_eq!(
            run_family_at(&text_system, &layout, 1).as_deref(),
            Some("FirstEmoji001")
        );
        let loaded = loaded_family_names(&text_system);
        assert!(loaded.iter().any(|name| name == "Emoji"));
        assert!(loaded.iter().any(|name| name == "FirstEmoji001"));
        assert!(!loaded.iter().any(|name| name == "SecondEmoji02"));

        let state = text_system.0.read();
        let faces = state.emoji_faces.as_ref().expect("emoji faces cached");
        let second = faces
            .iter()
            .find(|candidate| candidate.family == "SecondEmoji02")
            .expect("second emoji face listed");
        assert!(matches!(second.state, EmojiFaceState::Unloaded { .. }));
        Ok(())
    }

    #[test]
    fn add_fonts_invalidates_cached_emoji_face_candidates() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![Cow::Borrowed(LILEX)])?;
        let font_id = text_system.font_id(&gpui::font("Lilex"))?;
        let text = "A\u{fe0f}";
        let _ = text_system.layout_line(
            text,
            gpui::px(16.),
            &[FontRun {
                len: text.len(),
                font_id,
            }],
        );
        assert_eq!(
            text_system.0.read().emoji_faces.as_ref().map(Vec::len),
            Some(0)
        );

        text_system.add_fonts(vec![Cow::Owned(rename_family(
            COLOR_FONT,
            "GpuiTestColor",
            "LateEmojiFont",
        ))])?;
        assert!(text_system.0.read().emoji_faces.is_none());
        let layout = text_system.layout_line(
            text,
            gpui::px(16.),
            &[FontRun {
                len: text.len(),
                font_id,
            }],
        );
        assert_eq!(
            run_family_at(&text_system, &layout, 0).as_deref(),
            Some("LateEmojiFont")
        );
        Ok(())
    }

    #[test]
    fn emoji_presentation_depends_on_the_whole_grapheme() {
        for text in [
            "😀",
            "🇯🇵",
            "👩\u{200d}💻",
            "☹\u{fe0f}",
            "1\u{fe0f}\u{20e3}",
            "☝🏽",
            "❤\u{200d}🔥",
        ] {
            assert!(has_emoji_presentation(text), "{text}");
        }
        for text in ["a", "字", "1", "©", "™", "☹", "❤", "😀\u{fe0e}"] {
            assert!(!has_emoji_presentation(text), "{text}");
        }
    }

    /// Every code point of `Bidi_Class=B`, each of which starts a new bidi
    /// paragraph and so can split one line into mixed-direction paragraphs.
    const SEPARATORS: &[char] = &[
        '\u{000a}', '\u{000d}', '\u{001c}', '\u{001d}', '\u{001e}', '\u{0085}', '\u{2029}',
    ];

    fn text_system() -> Result<CosmicTextSystem> {
        let text_system = CosmicTextSystem::new_without_system_fonts("IBM Plex Sans");
        text_system.add_fonts(vec![Cow::Borrowed(IBM_PLEX)])?;
        Ok(text_system)
    }

    #[test]
    fn font_bounds_match_unscaled_head_corners() -> Result<()> {
        let system = text_system()?;
        system.add_fonts(vec![Cow::Borrowed(LILEX)])?;
        for (family, min, max) in [
            ("IBM Plex Sans", point(-260., -245.), point(1241., 1119.)),
            ("Lilex", point(-1715., -372.), point(848., 1119.)),
        ] {
            let id = system.font_id(&gpui::font(family))?;
            assert_eq!(
                system.font_metrics(id).bounding_box,
                Bounds::from_corners(min, max)
            );
        }
        Ok(())
    }

    /// The OS/2 table has cap and x heights since version 2. DejaVu, for example, has version 1.
    #[test]
    fn fonts_without_cap_and_x_heights_use_the_heights_of_their_letters() -> Result<()> {
        let mut font = rename_family(IBM_PLEX, "IBM Plex Sans", "IBM Plex Old1");
        let record = font
            .windows(4)
            .position(|tag| tag == b"OS/2")
            .context("missing OS/2 table")?;
        let offset = u32::from_be_bytes(font[record + 8..record + 12].try_into()?) as usize;
        font[offset..offset + 2].copy_from_slice(&1u16.to_be_bytes());
        let system = text_system()?;
        system.add_fonts(vec![Cow::Owned(font)])?;

        for family in ["IBM Plex Sans", "IBM Plex Old1"] {
            let metrics = system.font_metrics(system.font_id(&gpui::font(family))?);
            assert_eq!(
                (metrics.cap_height, metrics.x_height),
                (698., 516.),
                "{family}"
            );
        }
        Ok(())
    }

    #[cfg(feature = "test-support")]
    #[test]
    fn masked_lines_preserve_visible_ink() -> Result<()> {
        use gpui::{
            AppContext as _, ContentMask, Context, FontStyle, FontWeight, IntoElement, Render,
            Styled as _, TextAlign, TextRun, Window, black, canvas, font, px,
        };

        struct Sample;
        impl Render for Sample {
            fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
                canvas(
                    |_, _, _| (),
                    |_, _, window, cx| {
                        let italic = Font {
                            style: FontStyle::Italic,
                            ..font("IBM Plex Sans")
                        };
                        let bold = Font {
                            weight: FontWeight::BOLD,
                            ..font("GpuiTestVariable")
                        };
                        let regular = font("IBM Plex Sans");
                        for (font, text, y, height, x_clip, y_clip) in [
                            (italic, "j", 10., 50., 20.0..60., 10.0..70.),
                            (bold, "l", 80., 50., 68.0..70., 80.0..140.),
                            (regular, "p", 150., 160., 20.0..120., 225.0..295.),
                        ] {
                            let run = TextRun {
                                font,
                                len: 1,
                                color: black(),
                                ..Default::default()
                            };
                            let line =
                                window
                                    .text_system()
                                    .shape_line(text.into(), px(40.), &[run], None);
                            let origin = point(px(60.), px(y));
                            let bounds = Bounds::from_corners(
                                point(px(x_clip.start), px(y_clip.start)),
                                point(px(x_clip.end), px(y_clip.end)),
                            );
                            window.with_content_mask(Some(ContentMask { bounds }), |window| {
                                let glyph = &line.runs[0].glyphs[0];
                                let baseline =
                                    (px(height) - line.ascent - line.descent) / 2. + line.ascent;
                                window
                                    .paint_glyph(
                                        origin + point(px(0.), baseline) + glyph.position,
                                        line.runs[0].font_id,
                                        glyph.id,
                                        line.font_size,
                                        black(),
                                    )
                                    .unwrap();
                                line.paint(origin, px(height), TextAlign::Left, None, window, cx)
                                    .unwrap();
                            });
                        }
                    },
                )
                .size_full()
            }
        }

        let system = text_system()?;
        system.add_fonts(vec![
            Cow::Borrowed(include_bytes!(
                "../../../assets/fonts/ibm-plex-sans/IBMPlexSans-Italic.ttf"
            )),
            Cow::Borrowed(include_bytes!("../../gpui/test_fonts/GpuiTestVariable.ttf")),
        ])?;
        let mut cx = gpui::HeadlessAppContext::new(Arc::new(system));
        let window = cx.open_window(size(px(200.), px(320.)), |_, cx| cx.new(|_| Sample))?;
        cx.update_window(window.into(), |_, window, cx| {
            window.draw(cx).clear(cx);
            let mut sprites = window.rendered_scene().monochrome_sprites.clone();
            assert_eq!(sprites.len(), 6);
            sprites.sort_by_key(|sprite| sprite.content_mask.bounds.top());
            for pair in sprites.chunks_exact(2) {
                assert_eq!(pair[0].bounds, pair[1].bounds);
                assert_eq!(pair[0].tile, pair[1].tile);
            }
        })?;
        Ok(())
    }

    #[test]
    fn typographic_bounds_preserve_bearings_and_empty_outlines() -> Result<()> {
        let system = text_system()?;
        let id = system.font_id(&gpui::font("IBM Plex Sans"))?;
        let space = system.glyph_for_char(id, ' ').context("missing space")?;
        assert!(system.advance(id, space)?.width > 0.);
        assert_eq!(system.typographic_bounds(id, space)?, Bounds::default());

        let glyph = system.glyph_for_char(id, 'p').context("missing p")?;
        let bounds = system.typographic_bounds(id, glyph)?;
        assert!(bounds.origin.x > 0.);
        assert!(bounds.origin.y < 0.);
        assert!(bounds.size.width > 0.);
        assert!(bounds.size.width < system.advance(id, glyph)?.width);
        Ok(())
    }

    #[test]
    fn system_rendering_mode_reports_changes() -> Result<()> {
        let text_system = text_system()?;
        let font_id = text_system.font_id(&gpui::font("IBM Plex Sans"))?;
        let recommended = || text_system.recommended_rendering_mode(font_id, gpui::px(14.));

        assert_eq!(recommended(), TextRenderingMode::Subpixel);
        assert!(!text_system.set_system_rendering_mode(SystemTextRenderingMode::Subpixel));
        assert!(text_system.set_system_rendering_mode(SystemTextRenderingMode::Grayscale));
        assert_eq!(recommended(), TextRenderingMode::Grayscale);
        assert!(!text_system.set_system_rendering_mode(SystemTextRenderingMode::Grayscale));
        assert!(text_system.set_system_rendering_mode(SystemTextRenderingMode::Subpixel));
        assert_eq!(recommended(), TextRenderingMode::Subpixel);
        Ok(())
    }

    #[test]
    fn cached_font_resolution_does_not_wait_for_cold_lookups() -> Result<()> {
        for family in ["IBM Plex Sans", "Missing Font"] {
            let platform_text_system = Arc::new(text_system()?);
            let text_system = gpui::TextSystem::new(platform_text_system.clone());
            let cached = gpui::font(family);
            let expected = platform_text_system.font_id(&gpui::font("IBM Plex Sans"))?;
            assert_eq!(text_system.resolve_font(&cached), expected);
            let (sender, receiver) = mpsc::channel();

            thread::scope(|scope| {
                let backend = platform_text_system.0.read();
                let deadline = Instant::now() + Duration::from_secs(5);
                let cold = scope.spawn(|| text_system.resolve_font(&cached.clone().bold()));
                while platform_text_system.0.try_read().is_some() && Instant::now() < deadline {
                    thread::yield_now();
                }
                let cold_waiting = platform_text_system.0.try_read().is_none();
                let warm = scope.spawn(|| sender.send(text_system.resolve_font(&cached)));
                let result =
                    receiver.recv_timeout(deadline.saturating_duration_since(Instant::now()));
                drop(backend);
                let cold_result = cold.join();
                let warm_result = warm.join();

                assert!(cold_waiting);
                assert_eq!(result.expect("cached lookup blocked"), expected);
                assert_eq!(cold_result.expect("cold lookup panicked"), expected);
                warm_result
                    .expect("warm lookup panicked")
                    .expect("receiver dropped");
            });
        }
        Ok(())
    }

    #[test]
    fn adding_fonts_retries_cached_font_failures() -> Result<()> {
        let platform_text_system = Arc::new(CosmicTextSystem::new_without_system_fonts("Lilex"));
        let text_system = gpui::TextSystem::new(platform_text_system.clone());
        text_system.add_fonts(vec![Cow::Borrowed(IBM_PLEX)])?;
        let original_fallback = platform_text_system.font_id(&gpui::font("IBM Plex Sans"))?;
        let requests = [
            gpui::Font::default(),
            gpui::font("Lilex"),
            gpui::font("Missing Font"),
        ];
        for requested in &requests {
            assert_eq!(text_system.resolve_font(requested), original_fallback);
        }
        assert_eq!(
            text_system.get_font_for_id(original_fallback),
            Some(gpui::font("IBM Plex Sans"))
        );

        text_system.add_fonts(vec![Cow::Borrowed(LILEX)])?;
        for (requested, resolved) in requests.iter().zip([".SystemUIFont", "Lilex", "Lilex"]) {
            let installed = platform_text_system.font_id(&gpui::font(resolved))?;
            assert_ne!(installed, original_fallback);
            assert_eq!(text_system.resolve_font(requested), installed);
        }
        Ok(())
    }

    #[test]
    fn exact_family_spelling_wins_over_another_case() -> Result<()> {
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Borrowed(LILEX),
            Cow::Owned(rename_family(LILEX, "Lilex", "LILEX")),
        ])?;
        let face = |family: &'static str| -> Result<_> {
            let font_id = text_system.font_id(&gpui::font(family))?;
            Ok(text_system.0.read().loaded_fonts[font_id.0].font.id())
        };
        assert_ne!(face("Lilex")?, face("LILEX")?);
        Ok(())
    }

    #[test]
    fn font_properties_describe_the_selected_face() -> Result<()> {
        let text_system = text_system()?;
        let regular = gpui::font("IBM Plex Sans");
        let regular_id = text_system.font_id(&regular)?;
        for (weight, style) in [
            (gpui::FontWeight::MEDIUM, gpui::FontStyle::Normal),
            (gpui::FontWeight::BOLD, gpui::FontStyle::Italic),
            (gpui::FontWeight::NORMAL, gpui::FontStyle::Oblique),
        ] {
            let requested = Font {
                weight,
                style,
                ..regular.clone()
            };
            let font_id = text_system.font_id(&requested)?;
            assert_eq!(font_id, regular_id);
            assert_eq!(
                text_system.font_weight_and_style(font_id)?,
                (gpui::FontWeight::NORMAL, gpui::FontStyle::Normal)
            );
        }
        Ok(())
    }

    /// `data` with the weight class of its `OS/2` table set to `weight`.
    fn with_weight(data: &[u8], weight: u16) -> Result<Vec<u8>> {
        let record = data
            .windows(4)
            .position(|tag| tag == b"OS/2")
            .context("no OS/2 table")?;
        let offset = data
            .get(record + 8..record + 12)
            .context("truncated font")?;
        let offset = u32::from_be_bytes(offset.try_into()?) as usize;
        let mut data = data.to_vec();
        data.get_mut(offset + 4..offset + 6)
            .context("truncated OS/2 table")?
            .copy_from_slice(&weight.to_be_bytes());
        Ok(data)
    }

    #[test]
    fn missing_weights_are_matched_in_css_order() -> Result<()> {
        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        text_system.add_fonts(vec![
            Cow::Owned(with_weight(LILEX, 300)?),
            Cow::Owned(with_weight(LILEX, 500)?),
            Cow::Owned(with_weight(LILEX, 700)?),
        ])?;
        for (requested, expected) in [
            (100., 300.),
            (400., 500.),
            (500., 500.),
            (600., 700.),
            (900., 700.),
        ] {
            let font_id = text_system.font_id(&Font {
                weight: gpui::FontWeight(requested),
                ..gpui::font("Lilex")
            })?;
            let (weight, _) = text_system.font_weight_and_style(font_id)?;
            assert_eq!(weight, gpui::FontWeight(expected), "requested {requested}");
        }
        Ok(())
    }

    fn layout_text(text_system: &CosmicTextSystem, text: &str) -> Result<LineLayout> {
        let font_id = text_system.font_id(&gpui::font("IBM Plex Sans"))?;
        let runs = [FontRun {
            len: text.len(),
            font_id,
        }];
        Ok(text_system.layout_line(text, gpui::px(14.0), &runs))
    }

    #[test]
    fn missing_glyph_sink_can_read_font_state() -> Result<()> {
        struct Sink(
            std::sync::Weak<CosmicTextSystem>,
            mpsc::Sender<MissingGlyph>,
        );

        impl MissingGlyphSink for Sink {
            fn report(&self, glyphs: Vec<MissingGlyph>) {
                assert!(self.0.upgrade().unwrap().0.try_read().is_some());
                for glyph in glyphs {
                    self.1.send(glyph).unwrap();
                }
            }
        }

        let system = Arc::new(text_system()?);
        let (sender, receiver) = mpsc::channel();
        system.set_missing_glyph_sink(Some(Arc::new(Sink(Arc::downgrade(&system), sender))));
        layout_text(&system, "\u{05d0}")?;
        assert_eq!(receiver.try_recv()?.grapheme(), "\u{05d0}");
        Ok(())
    }

    #[test]
    fn rtl_span_marking_preserves_fonts_across_direction_changes() {
        let text = "a א-ב c א-ב d";
        let first = fid(7);
        let second = fid(9);
        let font_boundary = "a א-".len();
        let mut attrs_list = AttrsList::new(&Attrs::new());
        attrs_list.add_span(
            0..font_boundary,
            &Attrs::new().metadata(span_metadata(first, false)),
        );
        attrs_list.add_span(
            font_boundary..text.len(),
            &Attrs::new().metadata(span_metadata(second, false)),
        );

        assert!(!mark_right_to_left_spans(text, text.len(), &mut attrs_list));

        let mut start = 0;
        for (fragment, font_id, right_to_left) in [
            ("a ", first, false),
            ("א-", first, true),
            ("ב", second, true),
            (" c ", second, false),
            ("א-ב", second, true),
            (" d", second, false),
        ] {
            let end = start + fragment.len();
            assert_eq!(&text[start..end], fragment);
            for byte in start..end {
                assert_eq!(
                    attrs_list.get_span(byte).metadata,
                    span_metadata(font_id, right_to_left),
                    "Байт {byte} во фрагменте {fragment:?}",
                );
            }
            start = end;
        }
        assert_eq!(start, text.len());
    }

    #[test]
    fn adjacent_spans_that_use_the_same_fallback_share_one_run() -> Result<()> {
        let system = text_system()?;
        system.add_fonts(vec![Cow::Borrowed(LILEX), Cow::Borrowed(NOTO_HEBREW)])?;
        let runs = [
            FontRun {
                len: "א".len(),
                font_id: system.font_id(&gpui::font("IBM Plex Sans"))?,
            },
            FontRun {
                len: "ב".len(),
                font_id: system.font_id(&gpui::font("Lilex"))?,
            },
        ];
        let layout = system.layout_line("אב", gpui::px(16.), &runs);
        assert_eq!(layout.runs.len(), 1);
        assert_eq!(
            run_family_at(&system, &layout, 0).as_deref(),
            Some("Noto Sans Hebrew")
        );
        assert!(
            layout.runs[0]
                .glyphs
                .iter()
                .map(|glyph| glyph.index)
                .eq(["א".len(), 0])
        );
        Ok(())
    }

    #[test]
    fn rtl_layout_preserves_glyph_order_within_a_cluster() -> Result<()> {
        let text_system = text_system()?;
        text_system.add_fonts(vec![
            Cow::Borrowed(include_bytes!(
                "../../gpui_visual_tests/fonts/noto/NotoSansArabic-Regular.ttf"
            )),
            Cow::Borrowed(include_bytes!(
                "../../gpui_visual_tests/fonts/noto/NotoSansHebrew-Regular.ttf"
            )),
        ])?;
        let font_id = text_system.font_id(&Font {
            fallbacks: Some(FontFallbacks::from_fonts(vec![
                "Noto Sans Arabic".into(),
                "Noto Sans Hebrew".into(),
            ])),
            ..gpui::font("IBM Plex Sans")
        })?;
        // Exercise both a single shaping run and a switch to Hebrew mid-word.
        for text in ["الأسطر", "الأسطرא"] {
            let runs = [FontRun {
                len: text.len(),
                font_id,
            }];
            let layout = text_system.layout_line(text, gpui::px(16.), &runs);
            let (last_index, _) = text.char_indices().next_back().unwrap();
            assert_eq!(layout.runs[0].glyphs[0].index, last_index);
            // Noto Sans Arabic shapes أ as a base followed by a raised hamza.
            // Sorting by x or reversing all glyphs would put the mark first.
            let alef = text.find('أ').unwrap();
            let cluster = layout
                .runs
                .iter()
                .flat_map(|run| &run.glyphs)
                .filter(|glyph| glyph.index == alef)
                .collect::<Vec<_>>();
            assert_eq!(cluster.len(), 2);
            assert!(cluster[0].position.y > cluster[1].position.y, "{cluster:?}");
        }
        Ok(())
    }

    #[test]
    fn marked_letters_start_at_their_own_left_edge() -> Result<()> {
        let (text_system, font_id) = hebrew_text_system()?;
        let layout_line = |text: &str| {
            let runs = [FontRun {
                len: text.len(),
                font_id,
            }];
            text_system.layout_line(text, gpui::px(16.), &runs)
        };
        // A mark must not move the edge of its letter when the letter reads against the line.
        let marked = [
            layout_line("a \u{5d1}\u{5b8}\u{5d1}").x_for_index(2),
            layout_line("\u{5d0} x\u{301} \u{5d0}").x_for_index(3),
        ];
        let plain = [
            layout_line("a \u{5d1}\u{5d1}").x_for_index(2),
            layout_line("\u{5d0} x \u{5d0}").x_for_index(3),
        ];
        assert_eq!(marked, plain);
        Ok(())
    }

    #[test]
    fn clusters_in_right_to_left_lines_start_at_their_leftmost_letter() -> Result<()> {
        let text_system = text_system()?;
        text_system.add_fonts(vec![
            Cow::Borrowed(NOTO_HEBREW),
            Cow::Borrowed(include_bytes!(
                "../../gpui_visual_tests/fonts/noto/NotoSansDevanagari-Regular.ttf"
            )),
        ])?;
        let font_id = text_system.font_id(&Font {
            fallbacks: Some(FontFallbacks::from_fonts(vec![
                "Noto Sans Hebrew".into(),
                "Noto Sans Devanagari".into(),
            ])),
            ..gpui::font("IBM Plex Sans")
        })?;
        // The vowel sign is drawn before its consonant, and no font here joins the emoji.
        for (text, cluster) in [
            ("\u{5d0} नि \u{5d1}", "नि"),
            (
                "\u{5d0} \u{1f469}\u{200d}\u{1f469} \u{5d1}",
                "\u{1f469}\u{200d}\u{1f469}",
            ),
        ] {
            let runs = [FontRun {
                len: text.len(),
                font_id,
            }];
            let layout = text_system.layout_line(text, gpui::px(16.), &runs);
            let start = text.find(cluster).unwrap();
            let glyphs = layout
                .runs
                .iter()
                .flat_map(|run| &run.glyphs)
                .filter(|glyph| glyph.index == start)
                .collect::<Vec<_>>();
            assert!(glyphs.len() > 1, "{text:?}: {glyphs:?}");
            let left = glyphs.iter().map(|glyph| glyph.position.x);
            let left = left.reduce(Pixels::min).unwrap();
            assert_eq!(layout.x_for_index(start), left, "{text:?}: {glyphs:?}");

            let selected = layout.selection_bounds_for_range(0..text.len(), gpui::px(20.));
            let selected_width: Pixels = selected.iter().map(|bounds| bounds.size.width).sum();
            assert!(
                (selected_width - layout.width).abs() < gpui::px(0.01),
                "{text:?}: {selected_width} of {} is selected",
                layout.width
            );
        }
        Ok(())
    }

    fn hebrew_text_system() -> Result<(CosmicTextSystem, FontId)> {
        let text_system = text_system()?;
        text_system.add_fonts(vec![Cow::Borrowed(NOTO_HEBREW)])?;
        let font_id = text_system.font_id(&Font {
            fallbacks: Some(FontFallbacks::from_fonts(vec!["Noto Sans Hebrew".into()])),
            ..gpui::font("IBM Plex Sans")
        })?;
        Ok((text_system, font_id))
    }

    #[test]
    fn shaped_words_are_reused_only_in_the_same_direction() -> Result<()> {
        let (warm, font_id) = hebrew_text_system()?;
        let layout_line = |text_system: &CosmicTextSystem, text: &str| {
            let runs = [FontRun {
                len: text.len(),
                font_id,
            }];
            text_system.layout_line(text, gpui::px(16.), &runs)
        };
        for text in [
            "(a) (b) [a] <a>",
            "(\u{05d0}) (\u{05d1}) [\u{05d0}] <\u{05d0}>",
            "a (b) \u{05d0} (\u{05d1}) ( a (\u{05d0} b) (",
            "\u{05d0} (\u{05d1}) a (b) ) 12 (",
            "\u{202e}(a) b\u{202c} (a) b",
            "\u{05d0} \u{2067}\u{2067}",
            "\u{2060}\u{2060}",
            "a \u{05d0}\u{200b}\u{2060}\u{2060}",
            "a\u{2067}\u{05d0} \u{2067}\u{2067}",
            "a \u{202d}\u{05d0}\u{05d1}\u{202c} b",
            "\u{0661} (\u{0662}) \u{0661}(\u{0662} (",
            "(a) (b) [a] <a>",
        ] {
            let (cold, _) = hebrew_text_system()?;
            let expected = format!("{:?}", layout_line(&cold, text));
            for _ in 0..2 {
                let layout = layout_line(&warm, text);
                assert_eq!(format!("{layout:?}"), expected, "{text:?}");
            }
        }

        // Only the first character has a font run.
        for text in ["a (", "\u{05d0} ("] {
            let runs = [FontRun {
                len: text.chars().next().unwrap().len_utf8(),
                font_id,
            }];
            let (cold, _) = hebrew_text_system()?;
            let expected = cold.layout_line(text, gpui::px(16.), &runs);
            let layout = warm.layout_line(text, gpui::px(16.), &runs);
            assert_eq!(format!("{layout:?}"), format!("{expected:?}"), "{text:?}");
        }

        // A word that starts in a font run is not split where the run ends.
        warm.add_fonts(vec![Cow::Borrowed(include_bytes!(
            "../../../assets/fonts/ibm-plex-sans/IBMPlexSans-SemiBold.ttf"
        ))])?;
        for text in ["\u{05d0} ((", "\u{05d0} ( )"] {
            let runs = [FontRun {
                len: "\u{05d0} (".len(),
                font_id: warm.font_id(&gpui::font("IBM Plex Sans").bold())?,
            }];
            let layout = warm.layout_line(text, gpui::px(16.), &runs);
            let mut bracket_fonts = layout.runs.iter().flat_map(|run| {
                let brackets = run
                    .glyphs
                    .iter()
                    .filter(|glyph| text[glyph.index..].starts_with(['(', ')']));
                brackets.map(|_| run.font_id)
            });
            assert!(bracket_fonts.all_equal(), "{text:?}");
        }

        let bracket = |text: &str| {
            let layout = layout_line(&warm, text);
            let index = text.find('(').unwrap();
            let mut glyphs = layout.runs.iter().flat_map(|run| &run.glyphs);
            glyphs.find(|glyph| glyph.index == index).unwrap().id
        };
        assert_ne!(bracket("a ( b"), bracket("\u{05d0} ( \u{05d1}"));
        Ok(())
    }

    #[test]
    fn shaped_words_are_trimmed_and_follow_font_changes() -> Result<()> {
        let text_system = text_system()?;
        let font_id = text_system.font_id(&gpui::font("IBM Plex Sans"))?;
        let is_cached = |word: &str| {
            let mut state = text_system.0.write();
            let properties = state.font_match_properties(font_id).unwrap();
            let attrs = properties.attributes(font_id, &properties.primary_family_name);
            let key = cosmic_text::ShapeRunKey {
                text: word.to_string(),
                default_attrs: cosmic_text::AttrsOwned::new(&Attrs::new()),
                attrs_spans: vec![(0..word.len(), cosmic_text::AttrsOwned::new(&attrs))],
            };
            state.font_system.shape_run_cache.get(&key).is_some()
        };
        layout_text(&text_system, "first")?;
        assert!(is_cached("first"));
        for line in 0..4_000 {
            layout_text(&text_system, &format!("line {line} of the text"))?;
        }
        assert!(is_cached("text"));
        assert!(!is_cached("first"));
        layout_text(&text_system, &"word ".repeat(SHAPED_TEXT_BEFORE_TRIM))?;
        assert!(!is_cached("word"));

        let has_missing_glyph = || -> Result<bool> {
            let layout = layout_text(&text_system, "\u{05d0}\u{05d1}")?;
            let mut glyphs = layout.runs.iter().flat_map(|run| &run.glyphs);
            Ok(glyphs.any(|glyph| glyph.id == GlyphId(0)))
        };
        assert!(has_missing_glyph()?);
        text_system.add_fonts(vec![Cow::Borrowed(NOTO_HEBREW)])?;
        assert!(!has_missing_glyph()?);
        Ok(())
    }

    #[test]
    fn rtl_layout_keeps_a_leading_number() -> Result<()> {
        let text_system = text_system()?;
        text_system.add_fonts(vec![
            Cow::Borrowed(include_bytes!(
                "../../gpui_visual_tests/fonts/noto/NotoSansArabic-Regular.ttf"
            )),
            Cow::Borrowed(include_bytes!(
                "../../gpui_visual_tests/fonts/noto/NotoSansHebrew-Regular.ttf"
            )),
        ])?;
        let font_id = text_system.font_id(&Font {
            fallbacks: Some(FontFallbacks::from_fonts(vec![
                "Noto Sans Arabic".into(),
                "Noto Sans Hebrew".into(),
            ])),
            ..gpui::font("IBM Plex Sans")
        })?;
        let layout = |text: &str| {
            let runs = [FontRun {
                len: text.len(),
                font_id,
            }];
            text_system.layout_line(text, gpui::px(16.), &runs)
        };
        for text in [
            "12 עברי",
            "12,345.67 עברי",
            "$50 עברי",
            "12:30 עברי",
            "03-1234567 עברי",
            "050 123 עברי",
            "1. עברי",
            "50% مرحبا",
            "22/12/2026 مرحبا",
            "עברי 12",
            "abc 12 עברי",
        ] {
            let mut indices = layout(text)
                .runs
                .iter()
                .flat_map(|run| &run.glyphs)
                .map(|glyph| glyph.index)
                .collect::<Vec<_>>();
            indices.sort_unstable();
            indices.dedup();
            let characters = text.char_indices().map(|(index, _)| index);
            assert_eq!(indices, characters.collect::<Vec<_>>(), "{text:?}");
        }
        let (whole, number, word) = (layout("12 עברי"), layout("12"), layout(" עברי"));
        let difference = whole.width - number.width - word.width;
        assert!(f32::from(difference).abs() < 0.01, "{difference:?}");
        Ok(())
    }

    #[test]
    fn adding_fonts_does_not_reload_loaded_fonts() -> Result<()> {
        let platform_text_system = Arc::new(text_system()?);
        let text_system = Arc::new(gpui::TextSystem::new(platform_text_system.clone()));
        let window_text_system = gpui::WindowTextSystem::new(text_system.clone());
        let text: SharedString = "cached text".into();
        let runs = [gpui::TextRun {
            len: text.len(),
            font: gpui::font("IBM Plex Sans"),
            ..Default::default()
        }];

        window_text_system.shape_line(text.clone(), gpui::px(14.0), &runs, None);
        let loaded_font_count = platform_text_system.0.read().loaded_fonts.len();

        text_system.add_fonts(vec![Cow::Borrowed(LILEX)])?;
        window_text_system.shape_line(text, gpui::px(14.0), &runs, None);

        assert_eq!(
            platform_text_system.0.read().loaded_fonts.len(),
            loaded_font_count
        );
        Ok(())
    }

    /// Lines with no separator take the fast path and must be shaped exactly as
    /// they were before paragraph splitting existed.
    #[test]
    fn layout_line_without_separators_takes_fast_path() -> Result<()> {
        let text_system = text_system()?;

        for text in [
            "hello world",
            "\u{05d0}\u{05d1}\u{05d2}",
            "mixed \u{05d0}\u{05d1}",
        ] {
            assert!(!contains_paragraph_separator(text), "{text:?}");
            let layout = layout_text(&text_system, text)?;
            assert_eq!(layout.len, text.len(), "{text:?}");
            assert!(layout.width > Pixels::ZERO, "{text:?}");
        }

        Ok(())
    }

    #[test]
    fn empty_font_runs_leave_nonempty_line_metrics_unchanged() -> Result<()> {
        let system = CosmicTextSystem::new_without_system_fonts("Lilex");
        system.add_fonts(vec![
            Cow::Borrowed(LILEX),
            Cow::Borrowed(include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf")),
        ])?;
        let letter = FontRun {
            len: 1,
            font_id: system.font_id(&gpui::font("GpuiTestColor"))?,
        };
        let empty = FontRun {
            len: 0,
            font_id: system.font_id(&gpui::font("Lilex"))?,
        };
        let metrics = |runs: &[FontRun]| {
            let layout = system.layout_line("A", gpui::px(20.), runs);
            (layout.ascent, layout.descent)
        };
        assert_eq!(metrics(&[empty, letter]), metrics(&[letter]));
        Ok(())
    }

    #[test]
    fn paragraph_separator_detection() {
        for separator in SEPARATORS {
            assert!(is_paragraph_separator(*separator), "{separator:?}");
            assert!(contains_paragraph_separator(&format!("a{separator}b")));
        }

        for text in [
            "",
            "plain ascii",
            "\u{05d0}",
            "tab\there",
            "emoji \u{1f600}",
        ] {
            assert!(!contains_paragraph_separator(text), "{text:?}");
        }
    }

    #[test]
    fn segments_share_font_runs_and_skip_empty_runs() {
        let runs = [
            FontRun {
                len: 3,
                font_id: fid(1),
            },
            FontRun {
                len: 0,
                font_id: fid(3),
            },
            FontRun {
                len: 4,
                font_id: fid(2),
            },
        ];

        let mut runs = runs.into_iter().peekable();
        assert_eq!(
            take_font_runs(&mut runs, 2).as_slice(),
            &[FontRun {
                len: 2,
                font_id: fid(1)
            }]
        );
        assert!(take_font_runs(&mut runs, 0).is_empty());
        assert_eq!(
            take_font_runs(&mut runs, 3).as_slice(),
            &[
                FontRun {
                    len: 1,
                    font_id: fid(1)
                },
                FontRun {
                    len: 2,
                    font_id: fid(2)
                },
            ]
        );
        assert_eq!(
            take_font_runs(&mut runs, 3).as_slice(),
            &[FontRun {
                len: 2,
                font_id: fid(2)
            }]
        );
        assert!(take_font_runs(&mut runs, 1).is_empty());
    }

    #[test]
    fn primary_wins_over_current_fallback_when_primary_covers() {
        let primary = fid(0);
        let fb = chain(&[1, 2]);
        let covers = |id: FontId, _: char| id == fid(0) || id == fid(1);
        assert_eq!(
            pick_covering_slot('a', Some(0), primary, &fb, &covers),
            None
        );
    }

    #[test]
    fn primary_preferred_over_fallback_when_both_cover() {
        let primary = fid(0);
        let fb = chain(&[1]);
        let covers = |_: FontId, _: char| true;
        assert_eq!(pick_covering_slot('a', None, primary, &fb, &covers), None);
    }

    #[test]
    fn falls_through_chain_in_order() {
        let primary = fid(0);
        let fb = chain(&[1, 2, 3]);
        // only fallback 2 at index 1 covers.
        let covers = |id: FontId, _: char| id == fid(2);
        assert_eq!(
            pick_covering_slot('字', None, primary, &fb, &covers),
            Some(1)
        );
    }

    #[test]
    fn no_coverage_returns_primary() {
        let primary = fid(0);
        let fb = chain(&[1, 2]);
        let covers = |_: FontId, _: char| false;
        // nothing covers. return `None` so the `cosmic-text` built in script
        // fallback can take over during shaping.
        assert_eq!(
            pick_covering_slot('\u{1F600}', Some(1), primary, &fb, &covers),
            None
        );
    }

    #[test]
    fn empty_chain_always_returns_primary() {
        let primary = fid(0);
        let fb: SmallVec<[(FontId, SharedString); 4]> = SmallVec::new();
        let covers = |_: FontId, _: char| false;
        assert_eq!(pick_covering_slot('a', None, primary, &fb, &covers), None);
    }

    #[test]
    fn slot_font_id_resolution() {
        let primary = fid(7);
        let fb = chain(&[10, 20]);
        assert_eq!(slot_font_id(None, primary, &fb), fid(7));
        assert_eq!(slot_font_id(Some(0), primary, &fb), fid(10));
        assert_eq!(slot_font_id(Some(1), primary, &fb), fid(20));
    }

    #[test]
    fn run_spans_with_no_chain_emit_one_primary_span() {
        let primary = fid(0);
        let fb: SmallVec<[(FontId, SharedString); 4]> = SmallVec::new();
        let covers = |_: FontId, _: char| false;
        let text = "hello";
        let spans = compute_run_spans(text, 0, text.len(), primary, &fb, &covers);
        assert_eq!(spans.as_slice(), &[span(0, text.len(), None, primary)]);
    }

    #[test]
    fn run_spans_ascii_caches_primary_coverage_and_handles_crlf() {
        use std::cell::Cell;
        let primary = fid(0);
        let fb = chain(&[1]);
        let calls = Cell::new(0usize);
        let text = "aaa\r\nbbb!!!";
        let spans = compute_run_spans(text, 0, text.len(), primary, &fb, &|font, ch| {
            if font == primary {
                calls.set(calls.get() + 1);
                ch != '!'
            } else {
                true
            }
        });
        // Distinct ASCII heads: 'a', '\r', 'b', '!' -> cached in u128; '!' misses primary and calls fallback lookup once per '!'.
        assert_eq!(calls.get(), 4);
        assert_eq!(
            spans.as_slice(),
            &[span(0, 8, None, primary), span(8, 11, Some(0), fid(1))]
        );
    }

    #[test]
    fn run_spans_use_byte_offsets_for_multibyte_chars() {
        let primary = fid(0);
        let fb = chain(&[1]);
        // primary covers ascii. fallback covers cjk.
        let covers = |id: FontId, ch: char| {
            if id == primary {
                ch.is_ascii()
            } else {
                !ch.is_ascii()
            }
        };
        let text = "a字b";
        let spans = compute_run_spans(text, 0, text.len(), primary, &fb, &covers);
        // '字' is 3 bytes so split is at 1 then 4.
        assert_eq!(
            spans.as_slice(),
            &[
                span(0, 1, None, primary),
                span(1, 4, Some(0), fid(1)),
                span(4, 5, None, primary),
            ]
        );
    }

    #[test]
    fn run_spans_respect_run_offset() {
        let primary = fid(0);
        let fb = chain(&[1]);
        let covers = |id: FontId, ch: char| {
            if id == primary {
                ch.is_ascii()
            } else {
                !ch.is_ascii()
            }
        };
        // outer text has a prefix that is not part of this run.
        let text = "xx字y";
        let run_offset = 2;
        let run_len = text.len() - run_offset;
        let spans = compute_run_spans(text, run_offset, run_len, primary, &fb, &covers);
        assert_eq!(
            spans.as_slice(),
            &[span(2, 5, Some(0), fid(1)), span(5, 6, None, primary)]
        );
    }

    #[test]
    fn run_spans_keep_combining_marks_with_base_in_fallback() {
        let primary = fid(0);
        let fb = chain(&[1]);
        // primary covers ascii only. fallback covers the base char.
        // combining mark must stay in the fallback span even when fallback
        // does not advertise coverage of it.
        let covers = |id: FontId, ch: char| {
            if id == primary {
                ch.is_ascii()
            } else {
                ch == '\u{0905}'
            }
        };
        // \u{0905} devanagari short a + \u{0902} candrabindu mark.
        let text = "\u{0905}\u{0902}";
        let spans = compute_run_spans(text, 0, text.len(), primary, &fb, &covers);
        assert_eq!(spans.as_slice(), &[span(0, text.len(), Some(0), fid(1))]);
    }

    #[test]
    fn run_spans_keep_zwj_inside_emoji_cluster() {
        let primary = fid(0);
        let fb = chain(&[1]);
        // only fallback covers the emoji codepoints. zwj must not split.
        let covers = |id: FontId, ch: char| id == fid(1) && ch != '\u{200D}';
        // family zwj sequence woman zwj girl.
        let text = "\u{1F469}\u{200D}\u{1F467}";
        let spans = compute_run_spans(text, 0, text.len(), primary, &fb, &covers);
        assert_eq!(spans.as_slice(), &[span(0, text.len(), Some(0), fid(1))]);
    }

    #[test]
    fn run_spans_collapse_adjacent_same_slot() {
        let primary = fid(0);
        let fb = chain(&[1]);
        let covers = |id: FontId, ch: char| {
            if id == primary {
                ch.is_ascii()
            } else {
                !ch.is_ascii()
            }
        };
        let text = "字字字";
        let spans = compute_run_spans(text, 0, text.len(), primary, &fb, &covers);
        assert_eq!(spans.as_slice(), &[span(0, text.len(), Some(0), fid(1))]);
    }

    #[test]
    fn run_spans_empty_run_returns_no_spans() {
        let primary = fid(0);
        let fb = chain(&[1]);
        let covers = |_: FontId, _: char| true;
        let spans = compute_run_spans("anything", 3, 0, primary, &fb, &covers);
        assert!(spans.is_empty());
    }

    #[test]
    fn weights_of_reads_face_data_without_populating_font_cache() {
        const VARIABLE_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestVariable.ttf");
        const STATIC_FONT: &[u8] =
            include_bytes!("../../gpui/test_fonts/GpuiTestFallback-Bold.ttf");

        let text_system = CosmicTextSystem::new_without_system_fonts("Lilex");
        let variable_data: Arc<dyn AsRef<[u8]> + Sync + Send> = Arc::new(VARIABLE_FONT);
        let static_data: Arc<dyn AsRef<[u8]> + Sync + Send> = Arc::new(STATIC_FONT);

        let (variable_id, static_id) =
            {
                let mut state = text_system.0.write();
                let variable_ids = state.font_system.db_mut().load_font_source(
                    cosmic_text::fontdb::Source::Binary(Arc::clone(&variable_data)),
                );
                let static_ids = state.font_system.db_mut().load_font_source(
                    cosmic_text::fontdb::Source::Binary(Arc::clone(&static_data)),
                );
                (variable_ids[0], static_ids[0])
            };

        let variable_refs_before = Arc::strong_count(&variable_data);
        let static_refs_before = Arc::strong_count(&static_data);

        let state = text_system.0.read();
        let variable_weights = state.weights_of(variable_id);
        let static_weights = state.weights_of(static_id);
        assert!(
            variable_weights.iter().all(|(_, axis)| axis.is_some()),
            "expected variable font weight axis, got {variable_weights:?}"
        );
        assert!(!variable_weights.is_empty());
        assert_eq!(
            static_weights.as_slice(),
            &[(cosmic_text::Weight::BOLD, None)]
        );
        assert_eq!(Arc::strong_count(&variable_data), variable_refs_before);
        assert_eq!(Arc::strong_count(&static_data), static_refs_before);
    }

    #[cfg(all(feature = "fontconfig", target_os = "linux", not(target_env = "ohos")))]
    #[test]
    fn resolves_the_configured_ui_family_only_when_requested() -> Result<()> {
        let system = CosmicTextSystem::new("sans-serif");
        assert!(system.0.read().font_system.db().is_empty());
        system.add_fonts(vec![Cow::Borrowed(IBM_PLEX)])?;
        system.font_id(&gpui::font("IBM Plex Sans"))?;
        let resolved = || {
            matches!(
                &system.0.read().system_font_fallback,
                SystemFontFamily::Fontconfig(name) if name.get().is_some()
            )
        };
        assert!(!resolved());
        system.font_id(&Font::default())?;
        assert!(resolved());
        Ok(())
    }

    #[test]
    fn system_fonts_are_promoted_only_when_used() -> Result<()> {
        let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut system_db = cosmic_text::fontdb::Database::new();
        system_db
            .load_font_file(manifest_dir.join("../../assets/fonts/lilex/Lilex-Regular.ttf"))?;
        system_db.load_font_file(
            manifest_dir.join("../gpui_visual_tests/fonts/noto/NotoSansHebrew-Regular.ttf"),
        )?;
        system_db.load_font_file(
            manifest_dir.join("../gpui_visual_tests/fonts/noto/NotoSansArabic-Regular.ttf"),
        )?;

        let text_system =
            CosmicTextSystem::from_locale_and_system_db("en-US".to_string(), system_db, "Lilex");
        text_system.add_fonts(vec![Cow::Borrowed(IBM_PLEX)])?;

        assert_eq!(
            text_system.all_font_names(),
            [
                "IBM Plex Sans",
                "Lilex",
                "Noto Sans Arabic",
                "Noto Sans Hebrew"
            ]
        );
        assert_eq!(
            text_system.generic_font_family(GenericFontFamily::Monospace),
            Some("Lilex".into())
        );
        assert_eq!(text_system.0.read().font_system.db().len(), 1);

        let primary = text_system.font_id(&gpui::font("IBM Plex Sans"))?;
        assert_eq!(text_system.0.read().font_system.db().len(), 1);

        let ascii = text_system.layout_line(
            "hello world",
            gpui::px(14.0),
            &[FontRun {
                len: "hello world".len(),
                font_id: primary,
            }],
        );
        assert!(
            ascii
                .runs
                .iter()
                .flat_map(|r| &r.glyphs)
                .all(|g| g.id != GlyphId(0))
        );
        assert_eq!(text_system.0.read().font_system.db().len(), 1);

        let missing_cjk = "hello \u{4e00}\u{4e01}";
        let _ = text_system.layout_line(
            missing_cjk,
            gpui::px(14.0),
            &[FontRun {
                len: missing_cjk.len(),
                font_id: primary,
            }],
        );
        assert_eq!(text_system.0.read().font_system.db().len(), 1);

        let hebrew = "\u{05d0}\u{05d1}";
        let shaped_hebrew = text_system.layout_line(
            hebrew,
            gpui::px(14.0),
            &[FontRun {
                len: hebrew.len(),
                font_id: primary,
            }],
        );
        assert!(
            shaped_hebrew
                .runs
                .iter()
                .flat_map(|r| &r.glyphs)
                .all(|g| g.id != GlyphId(0))
        );
        assert_eq!(text_system.0.read().font_system.db().len(), 2);

        let lilex = text_system.font_id(&gpui::font("Lilex"))?;
        assert_ne!(lilex, primary);
        assert_eq!(text_system.0.read().font_system.db().len(), 3);

        let arabic_fb = text_system
            .fallback_font(primary, '\u{0645}', &[])
            .context("expected Arabic system fallback")?;
        assert!(text_system.glyph_for_char(arabic_fb, '\u{0645}').is_some());
        assert_eq!(text_system.0.read().font_system.db().len(), 4);
        assert!(
            text_system
                .0
                .read()
                .system_db
                .faces()
                .all(|face| matches!(face.source, cosmic_text::fontdb::Source::File(_)))
        );
        Ok(())
    }

    #[test]
    fn lazy_system_fonts_match_eager_fallback_layout() -> Result<()> {
        let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let files = [
            manifest_dir.join("../../assets/fonts/lilex/Lilex-Regular.ttf"),
            manifest_dir.join("../../assets/fonts/lilex/Lilex-Bold.ttf"),
            manifest_dir.join("../gpui_visual_tests/fonts/noto/NotoSansHebrew-Regular.ttf"),
            manifest_dir.join("../gpui_visual_tests/fonts/noto/NotoSansArabic-Regular.ttf"),
        ];

        let mut lazy_db = cosmic_text::fontdb::Database::new();
        for path in &files {
            lazy_db.load_font_file(path)?;
        }
        let lazy =
            CosmicTextSystem::from_locale_and_system_db("en-US".to_string(), lazy_db, "Lilex");
        lazy.add_fonts(vec![Cow::Borrowed(IBM_PLEX)])?;

        let eager = CosmicTextSystem::new_without_system_fonts("Lilex");
        {
            let mut state = eager.0.write();
            for path in &files {
                state.font_system.db_mut().load_font_file(path)?;
            }
        }
        eager.add_fonts(vec![Cow::Borrowed(IBM_PLEX)])?;

        let lazy_primary = lazy.font_id(&gpui::font("IBM Plex Sans"))?;
        let eager_primary = eager.font_id(&gpui::font("IBM Plex Sans"))?;
        for text in [
            "hello world",
            "hello \u{4e00}\u{4e01}",
            "\u{05d0}\u{05d1} \u{0645}\u{0631}\u{062d}\u{0628}\u{0627}",
            "12 \u{05e2}\u{05d1}\u{05e8}\u{05d9} mixed",
        ] {
            let lazy_layout = lazy.layout_line(
                text,
                gpui::px(16.0),
                &[FontRun {
                    len: text.len(),
                    font_id: lazy_primary,
                }],
            );
            let eager_layout = eager.layout_line(
                text,
                gpui::px(16.0),
                &[FontRun {
                    len: text.len(),
                    font_id: eager_primary,
                }],
            );
            assert_eq!(lazy_layout.width, eager_layout.width, "{text:?}");
            assert_eq!(lazy_layout.ascent, eager_layout.ascent, "{text:?}");
            assert_eq!(lazy_layout.descent, eager_layout.descent, "{text:?}");
            let glyphs = |layout: &LineLayout| {
                layout
                    .runs
                    .iter()
                    .flat_map(|run| run.glyphs.iter())
                    .map(|g| (g.id, g.index, g.position, g.is_emoji))
                    .collect::<Vec<_>>()
            };
            assert_eq!(glyphs(&lazy_layout), glyphs(&eager_layout), "{text:?}");
        }
        Ok(())
    }

    #[test]
    fn system_emoji_fonts_are_promoted_lazily_one_at_a_time() -> Result<()> {
        const COLOR_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestColor.ttf");
        let mut system_db = cosmic_text::fontdb::Database::new();
        system_db.load_font_data(rename_family(COLOR_FONT, "GpuiTestColor", "FirstEmoji001"));
        system_db.load_font_data(rename_family(COLOR_FONT, "GpuiTestColor", "SecondEmoji02"));

        let text_system =
            CosmicTextSystem::from_locale_and_system_db("en-US".to_string(), system_db, "Lilex");
        text_system.add_fonts(vec![Cow::Borrowed(LILEX)])?;
        let font_id = text_system.font_id(&gpui::font("Lilex"))?;
        assert_eq!(text_system.0.read().font_system.db().len(), 1);

        let text = "AA\u{fe0f}A";
        let layout = text_system.layout_line(
            text,
            gpui::px(16.),
            &[FontRun {
                len: text.len(),
                font_id,
            }],
        );

        assert_eq!(
            run_family_at(&text_system, &layout, 1).as_deref(),
            Some("FirstEmoji001")
        );
        assert_eq!(text_system.0.read().font_system.db().len(), 2);
        let state = text_system.0.read();
        let faces = state.emoji_faces.as_ref().expect("emoji faces cached");
        let second = faces
            .iter()
            .find(|candidate| candidate.family == "SecondEmoji02")
            .expect("second system emoji face listed");
        assert!(matches!(
            second.state,
            EmojiFaceState::Unloaded {
                from_system_db: true,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    fn lazy_system_family_case_and_variable_weights_stay_lazy() -> Result<()> {
        const VARIABLE_FONT: &[u8] = include_bytes!("../../gpui/test_fonts/GpuiTestVariable.ttf");
        let mut system_db = cosmic_text::fontdb::Database::new();
        system_db.load_font_data(LILEX.to_vec());
        system_db.load_font_data(rename_family(LILEX, "Lilex", "LILEX"));
        system_db.load_font_data(VARIABLE_FONT.to_vec());

        let text_system =
            CosmicTextSystem::from_locale_and_system_db("en-US".to_string(), system_db, "Lilex");
        assert_eq!(text_system.0.read().font_system.db().len(), 0);

        let exact = text_system.font_id(&gpui::font("Lilex"))?;
        assert_eq!(text_system.0.read().font_system.db().len(), 1);

        let bold_var = text_system.font_id(&gpui::Font {
            weight: gpui::FontWeight::BOLD,
            ..gpui::font("GpuiTestVariable")
        })?;
        assert_ne!(bold_var, exact);
        assert_eq!(text_system.0.read().font_system.db().len(), 2);
        {
            let state = text_system.0.read();
            let loaded = &state.loaded_fonts[bold_var.0];
            assert!(loaded.weight_axis.is_some());
            assert_eq!(loaded.weight, cosmic_text::Weight::BOLD);
        }

        let mut ci_db = cosmic_text::fontdb::Database::new();
        ci_db.load_font_data(LILEX.to_vec());
        ci_db.load_font_data(VARIABLE_FONT.to_vec());
        let ci_system =
            CosmicTextSystem::from_locale_and_system_db("en-US".to_string(), ci_db, "Lilex");
        let lower = ci_system.font_id(&gpui::font("lilex"))?;
        assert_eq!(ci_system.0.read().font_system.db().len(), 1);
        assert!(ci_system.glyph_for_char(lower, 'a').is_some());
        Ok(())
    }
}
