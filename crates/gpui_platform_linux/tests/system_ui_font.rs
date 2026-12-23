//! Check default and explicitly requested faces against an isolated Fontconfig installation.
#![cfg(all(
    target_os = "linux",
    not(target_env = "ohos"),
    any(feature = "x11", feature = "wayland")
))]

use gpui::{Font, FontWeight, PlatformTextSystem, font};
use std::borrow::Cow;
use std::process::Command;

const CHILD: &str = "GPUI_TEST_SYSTEM_FONT";
const IBM: &[u8] = include_bytes!("../../../assets/fonts/ibm-plex-sans/IBMPlexSans-Regular.ttf");
const REGULAR: &[u8] = include_bytes!("../../../assets/fonts/lilex/Lilex-Regular.ttf");
const BOLD: &[u8] = include_bytes!("../../../assets/fonts/lilex/Lilex-Bold.ttf");

fn check_face(system: &dyn PlatformTextSystem, font: &Font, bytes: &[u8]) {
    let data = system.font_data(system.font_id(font).unwrap()).unwrap();
    assert_eq!(data.index, 0);
    assert!(
        data.data.as_ref().as_ref() == bytes,
        "incorrect face for {font:?}"
    );
}

#[test]
fn respects_the_configured_sans_serif_family() {
    if let Some(scenario) = std::env::var_os(CHILD) {
        let text = gpui_platform_linux::current_platform(true).text_system();
        if scenario == "no-fonts" {
            text.add_fonts(vec![Cow::Borrowed(IBM)]).unwrap();
            check_face(text.as_ref(), &Font::default(), IBM);
        } else {
            check_face(text.as_ref(), &Font::default(), REGULAR);
            check_face(
                text.as_ref(),
                &Font {
                    weight: FontWeight::BOLD,
                    ..Font::default()
                },
                BOLD,
            );
            check_face(text.as_ref(), &font("IBM Plex Sans"), IBM);
        }
        return;
    }

    for scenario in ["prefer-lilex", "no-fonts"] {
        let config = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fontconfig")
            .join(format!("{scenario}.conf"));
        #[expect(
            clippy::disallowed_methods,
            reason = "wait for the child using the isolated font configuration"
        )]
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "respects_the_configured_sans_serif_family",
                "--nocapture",
            ])
            .env(CHILD, scenario)
            .env("FONTCONFIG_FILE", config)
            .env("XDG_CACHE_HOME", env!("CARGO_TARGET_TMPDIR"))
            .output()
            .unwrap();
        assert!(
            output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
            "{scenario}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
