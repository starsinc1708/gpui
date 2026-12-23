use gpui_scheduler::Instant;
use std::{num::NonZeroUsize, rc::Rc, time::Duration};

use crate::{
    AnyElement, App, Element, ElementId, GlobalElementId, InspectorElementId, IntoElement,
    ParentElement, SpringAnimation, SpringConfig, SpringPlayback, SpringState, SpringTarget, Task,
    Window, linear,
};

use smallvec::SmallVec;

/// An animation that can be applied to an element.
#[derive(Clone)]
pub struct Animation {
    /// The amount of time for which this animation should run.
    /// At zero, a oneshot animation renders its end state right away, and a
    /// repeating one stays at its start state.
    pub duration: Duration,
    /// Whether to repeat this animation when it finishes
    pub oneshot: bool,
    /// Whether to derive the phase from a shared clock. See [`Animation::repeat_synced`].
    pub synced: bool,
    /// A function that maps normalized time to an animated value.
    /// The result may exceed 0..1 for easing functions that overshoot.
    pub easing: Rc<dyn Fn(f32) -> f32>,
    /// The maximum number of times per second this animation re-renders.
    /// When `None`, the animation re-renders on every frame.
    pub max_fps: Option<f32>,
    /// The number of equal steps this animation advances in. See [`Animation::with_steps`].
    /// When `None`, the animation advances continuously.
    pub steps: Option<NonZeroUsize>,
}

impl Animation {
    /// Create a new animation with the given duration.
    /// By default the animation will only run once and will use a linear easing function.
    pub fn new(duration: Duration) -> Self {
        Self {
            duration,
            oneshot: true,
            synced: false,
            easing: Rc::new(linear),
            max_fps: None,
            steps: None,
        }
    }

    /// Set the animation to loop when it finishes.
    pub fn repeat(mut self) -> Self {
        self.oneshot = false;
        self
    }

    /// Set the animation to loop when it finishes, phase-locked to a clock shared by the whole [`App`].
    pub fn repeat_synced(mut self) -> Self {
        self.oneshot = false;
        self.synced = true;
        self
    }

    /// Sets the easing function used to map normalized time to an animated value.
    ///
    /// The output is not clamped, allowing physical easing functions such as
    /// springs to overshoot.
    pub fn with_easing(mut self, easing: impl Fn(f32) -> f32 + 'static) -> Self {
        self.easing = Rc::new(easing);
        self
    }

    /// Limit how often this animation re-renders. Instead of re-rendering on
    /// every frame, the animation schedules its next render `1 / max_fps`
    /// seconds after the current one. Values that are not finite and positive
    /// are ignored.
    pub fn with_max_fps(mut self, max_fps: f32) -> Self {
        self.max_fps = Some(max_fps);
        self
    }

    /// Advance time in `steps` equal steps instead of continuously, like CSS
    /// `steps()`. Normalized time is `0`, then `1 / steps`, and so on, and the
    /// animator receives the eased value of each step. The animation re-renders
    /// only when it steps, so [`Self::with_max_fps`] has no effect. A `steps` of
    /// zero is ignored.
    pub fn with_steps(mut self, steps: usize) -> Self {
        self.steps = NonZeroUsize::new(steps);
        self
    }

    fn frame(&self, start: Instant, now: Instant, cx: &App) -> (f32, NextFrame) {
        if cx.reduce_motion() || self.duration.is_zero() {
            return (if self.oneshot { 1.0 } else { 0.0 }, NextFrame::Done);
        }

        let mut elapsed = if self.synced {
            now - cx.synced_animation_epoch
        } else {
            now - start
        };

        if elapsed >= self.duration {
            if self.oneshot {
                return (1.0, NextFrame::Done);
            }
            // Reduce to the current cycle before f32 conversion loses the time between frames.
            elapsed = Duration::from_nanos_u128(elapsed.as_nanos() % self.duration.as_nanos());
        }

        if let Some(steps) = self.steps {
            // Steps rarely start on a whole nanosecond, so count them in integers.
            let (elapsed, duration) = (elapsed.as_nanos(), self.duration.as_nanos());
            let steps = steps.get() as u128;
            let step = elapsed * steps / duration;
            let delta = step as f32 / steps as f32;
            let starts_in = ((step + 1) * duration).div_ceil(steps) - elapsed;
            let deadline = now + Duration::from_nanos(starts_in as u64);
            return (delta, NextFrame::At(deadline));
        }

        let delta = elapsed.as_secs_f32() / self.duration.as_secs_f32();
        let next = match self.max_fps {
            Some(fps) if fps.is_finite() && fps > 0.0 => {
                NextFrame::At(now + Duration::from_secs_f32(1.0 / fps))
            }
            _ => NextFrame::Immediate,
        };
        (delta, next)
    }
}

/// When to render an animation again. Layout decides it and prepaint requests it, so that an
/// element that is only laid out, such as one inside a `.hidden()` parent, doesn't redraw the window.
#[derive(Default)]
pub(super) enum NextFrame {
    #[default]
    Done,
    Immediate,
    At(Instant),
}

/// An extension trait for adding the animation wrapper to both Elements and Components
///
/// Animations rendered through this trait automatically respect
/// [`App::reduce_motion`](crate::App::reduce_motion): when it is set,
/// the element is rendered in a static state (the end state for oneshot
/// animations, the start state for repeating ones) and no animation frames are
/// scheduled.
pub trait AnimationExt {
    /// Render this component or element with an animation
    fn with_animation(
        self,
        id: impl Into<ElementId>,
        animation: Animation,
        animator: impl Fn(Self, f32) -> Self + 'static,
    ) -> AnimationElement<Self>
    where
        Self: Sized,
    {
        AnimationElement {
            id: id.into(),
            element: Some(self),
            animator: Box::new(move |this, _, value| animator(this, value)),
            animations: smallvec::smallvec![animation],
            next_frame: NextFrame::default(),
        }
    }

    /// Render this component or element with a chain of animations.
    /// An empty chain renders the element unchanged and skips the animator.
    fn with_animations(
        self,
        id: impl Into<ElementId>,
        animations: Vec<Animation>,
        animator: impl Fn(Self, usize, f32) -> Self + 'static,
    ) -> AnimationElement<Self>
    where
        Self: Sized,
    {
        AnimationElement {
            id: id.into(),
            element: Some(self),
            animator: Box::new(animator),
            animations: animations.into(),
            next_frame: NextFrame::default(),
        }
    }

    /// Renders this component or element at the value produced by a spring.
    ///
    /// The element ID preserves position and velocity across target changes.
    /// A newly mounted spring starts at its target unless configured with
    /// [`SpringAnimation::from`].
    fn with_spring<T>(
        self,
        id: impl Into<ElementId>,
        animation: SpringAnimation<T>,
        animator: impl FnOnce(Self, T::Output) -> Self + 'static,
    ) -> SpringAnimationElement<Self>
    where
        Self: Sized,
        T: SpringTarget,
        T::Output: 'static,
    {
        let SpringAnimation {
            config,
            target,
            epsilon,
            initial,
            playback,
        } = animation;
        let scalar_target = target.target();
        SpringAnimationElement {
            id: id.into(),
            element: Some(self),
            config,
            target: scalar_target,
            epsilon,
            initial,
            playback,
            animator: Some(Box::new(move |this, value| {
                animator(this, target.resolve(value))
            })),
            settled: true,
        }
    }
}

impl<E: IntoElement + 'static> AnimationExt for E {}

/// A GPUI element that applies an animation to another element
pub struct AnimationElement<E> {
    id: ElementId,
    element: Option<E>,
    animations: SmallVec<[Animation; 1]>,
    animator: Box<dyn Fn(E, usize, f32) -> E + 'static>,
    next_frame: NextFrame,
}

/// A GPUI element driven by a stateful spring.
pub struct SpringAnimationElement<E> {
    id: ElementId,
    element: Option<E>,
    config: SpringConfig,
    target: f32,
    epsilon: f32,
    initial: Option<f32>,
    playback: SpringPlayback,
    animator: Option<Box<dyn FnOnce(E, f32) -> E + 'static>>,
    settled: bool,
}

impl<E: ParentElement> ParentElement for SpringAnimationElement<E> {
    fn extend(&mut self, elements: impl IntoIterator<Item = AnyElement>) {
        let Some(element) = &mut self.element else {
            return;
        };

        element.extend(elements);
    }
}

impl<E> SpringAnimationElement<E> {
    /// Returns a new [`SpringAnimationElement<E>`] after applying the given function
    /// to the element being animated.
    pub fn map_element(mut self, f: impl FnOnce(E) -> E) -> SpringAnimationElement<E> {
        self.element = self.element.map(f);
        self
    }
}

impl<E: ParentElement> ParentElement for AnimationElement<E> {
    fn extend(&mut self, elements: impl IntoIterator<Item = AnyElement>) {
        let Some(element) = &mut self.element else {
            return;
        };

        element.extend(elements);
    }
}

impl<E> AnimationElement<E> {
    /// Returns a new [`AnimationElement<E>`] after applying the given function
    /// to the element being animated.
    pub fn map_element(mut self, f: impl FnOnce(E) -> E) -> AnimationElement<E> {
        self.element = self.element.map(f);
        self
    }
}

struct AnimationState {
    start: Instant,
    animation_ix: usize,
    /// The re-render scheduled for the next step (see [`Animation::with_steps`])
    /// or capped frame (see [`Animation::with_max_fps`]), and when it is due.
    wake: Option<(Instant, Task<()>)>,
}

/// Re-renders the current view at `instant`, unless a re-render is already due by then.
pub(super) fn render_at(
    wake: &mut Option<(Instant, Task<()>)>,
    instant: Instant,
    window: &Window,
    cx: &App,
) {
    let now = cx.background_executor().now();
    if let Some((due, _)) = &*wake
        && now < *due
        && *due <= instant
    {
        return;
    }
    let view = window.current_view();
    let task = window.spawn(cx, async move |cx| {
        // A timer can fire early, and a render before `instant` would repeat the last one.
        loop {
            let delay = instant.saturating_duration_since(cx.background_executor().now());
            if delay.is_zero() {
                break;
            }
            cx.background_executor().timer(delay).await;
        }
        cx.update(move |_, cx| cx.notify(view)).ok();
    });
    // Replacing a wake that was due later drops it, which cancels its timer.
    *wake = Some((instant, task));
}

struct SpringElementState {
    /// Смещение от `spring_origin` сохраняет малые шаги вблизи большой цели.
    spring: SpringState,
    spring_origin: f32,
    target: f32,
    config: SpringConfig,
    initial: f32,
    playback: SpringPlayback,
    updated_at: Instant,
}

impl SpringElementState {
    fn spring_at_origin(&self, origin: f32) -> SpringState {
        if origin == self.spring_origin {
            return self.spring;
        }

        // Дополнительная точность сохраняет дробную часть при смене начала координат.
        let position =
            f64::from(self.spring_origin) + f64::from(self.spring.position) - f64::from(origin);
        SpringState {
            position: position as f32,
            velocity: self.spring.velocity,
        }
    }

    fn snap_to(&mut self, position: f32) {
        self.spring_origin = position;
        self.spring = SpringState::default();
    }
}

impl<E: IntoElement + 'static> Element for SpringAnimationElement<E> {
    type RequestLayoutState = AnyElement;
    type PrepaintState = ();

    fn id(&self) -> Option<ElementId> {
        Some(self.id.clone())
    }

    fn source_location(&self) -> Option<&'static core::panic::Location<'static>> {
        None
    }

    fn request_layout(
        &mut self,
        global_id: Option<&GlobalElementId>,
        _inspector_id: Option<&InspectorElementId>,
        window: &mut Window,
        cx: &mut App,
    ) -> (crate::LayoutId, Self::RequestLayoutState) {
        window.with_element_state_mut(global_id.unwrap(), |state, window| {
            let now = cx.background_executor().now();
            let initial = self.initial.unwrap_or(self.target);
            let state = state.get_or_insert_with(|| SpringElementState {
                spring: SpringState::default(),
                spring_origin: initial,
                target: self.target,
                config: self.config,
                initial,
                playback: self.playback,
                updated_at: now,
            });

            let elapsed = now.duration_since(state.updated_at).as_secs_f32();
            match state.playback {
                SpringPlayback::Running if elapsed > 0.0 => {
                    // Перенос к далёкой цели может округлить позицию, поэтому
                    // меняем начало координат только перед шагом.
                    let spring = state.spring_at_origin(state.target);
                    state.spring = state.config.step(spring, 0.0, elapsed);
                    state.spring_origin = state.target;
                }
                SpringPlayback::Running
                | SpringPlayback::Paused
                | SpringPlayback::Stopped
                | SpringPlayback::Completed
                | SpringPlayback::Cancelled => {}
            }

            state.config = self.config;
            state.target = self.target;

            let done = match self.playback {
                SpringPlayback::Running => {
                    let done = cx.reduce_motion()
                        || state.config.is_settled(
                            state.spring_at_origin(state.target),
                            0.0,
                            self.epsilon,
                        );
                    if done {
                        state.snap_to(state.target);
                    }
                    done
                }
                SpringPlayback::Paused => true,
                SpringPlayback::Stopped => {
                    state.spring.velocity = 0.0;
                    true
                }
                SpringPlayback::Completed => {
                    state.snap_to(state.target);
                    true
                }
                SpringPlayback::Cancelled => {
                    state.snap_to(state.initial);
                    true
                }
            };
            state.playback = self.playback;
            state.updated_at = now;

            let element = self.element.take().expect("should only be called once");
            let animator = self.animator.take().expect("should only be called once");
            let mut element =
                animator(element, state.spring_origin + state.spring.position).into_any_element();

            self.settled = done;

            (element.request_layout(window, cx), element)
        })
    }

    fn prepaint(
        &mut self,
        _id: Option<&GlobalElementId>,
        _inspector_id: Option<&InspectorElementId>,
        _bounds: crate::Bounds<crate::Pixels>,
        element: &mut Self::RequestLayoutState,
        window: &mut Window,
        cx: &mut App,
    ) -> Self::PrepaintState {
        if !self.settled {
            window.request_animation_frame();
        }
        element.prepaint(window, cx);
    }

    fn paint(
        &mut self,
        _id: Option<&GlobalElementId>,
        _inspector_id: Option<&InspectorElementId>,
        _bounds: crate::Bounds<crate::Pixels>,
        element: &mut Self::RequestLayoutState,
        _: &mut Self::PrepaintState,
        window: &mut Window,
        cx: &mut App,
    ) {
        element.paint(window, cx);
    }
}

impl<E: IntoElement + 'static> Element for AnimationElement<E> {
    type RequestLayoutState = AnyElement;
    type PrepaintState = ();

    fn id(&self) -> Option<ElementId> {
        Some(self.id.clone())
    }

    fn source_location(&self) -> Option<&'static core::panic::Location<'static>> {
        None
    }

    fn request_layout(
        &mut self,
        global_id: Option<&GlobalElementId>,
        _inspector_id: Option<&InspectorElementId>,
        window: &mut Window,
        cx: &mut App,
    ) -> (crate::LayoutId, Self::RequestLayoutState) {
        let element = self.element.take().expect("should only be called once");
        if self.animations.is_empty() {
            let mut element = element.into_any_element();
            return (element.request_layout(window, cx), element);
        }

        window.with_element_state_mut(global_id.unwrap(), |state, window| {
            let now = cx.background_executor().now();
            let state = state.get_or_insert_with(|| AnimationState {
                start: now,
                animation_ix: 0,
                wake: None,
            });
            let last = self.animations.len() - 1;
            let animation_ix = if cx.reduce_motion() {
                last
            } else {
                // The chain can be shorter than on the render that handed off to this index.
                state.animation_ix = state.animation_ix.min(last);
                state.animation_ix
            };
            let animation = &self.animations[animation_ix];
            let (delta, next) = animation.frame(state.start, now, cx);
            let delta = (animation.easing)(delta);

            debug_assert!(delta.is_finite(), "animated value should be finite");

            let mut element = (self.animator)(element, animation_ix, delta).into_any_element();

            self.next_frame = match next {
                NextFrame::Done if animation.oneshot && animation_ix < last => {
                    state.start = now;
                    state.animation_ix += 1;
                    state.wake = None;
                    NextFrame::Immediate
                }
                NextFrame::Done | NextFrame::Immediate | NextFrame::At(_) => next,
            };

            (element.request_layout(window, cx), element)
        })
    }

    fn prepaint(
        &mut self,
        global_id: Option<&GlobalElementId>,
        _inspector_id: Option<&InspectorElementId>,
        _bounds: crate::Bounds<crate::Pixels>,
        element: &mut Self::RequestLayoutState,
        window: &mut Window,
        cx: &mut App,
    ) -> Self::PrepaintState {
        match self.next_frame {
            NextFrame::Done => {}
            NextFrame::Immediate => window.request_animation_frame(),
            NextFrame::At(deadline) => window.with_element_state_mut::<AnimationState, _>(
                global_id.unwrap(),
                |state, window| {
                    if let Some(state) = state {
                        render_at(&mut state.wake, deadline, window, cx);
                    }
                },
            ),
        }
        element.prepaint(window, cx);
    }

    fn paint(
        &mut self,
        _id: Option<&GlobalElementId>,
        _inspector_id: Option<&InspectorElementId>,
        _bounds: crate::Bounds<crate::Pixels>,
        element: &mut Self::RequestLayoutState,
        _: &mut Self::PrepaintState,
        window: &mut Window,
        cx: &mut App,
    ) {
        element.paint(window, cx);
    }
}

#[cfg(test)]
mod tests {
    use std::{
        cell::{Cell, RefCell},
        rc::Rc,
        sync::Arc,
        time::Duration,
    };

    use crate::{
        Animation, Context, Div, ImageFrame, InteractiveElement, Pixels, Render, RenderImage,
        ScrollDelta, ScrollEvent, ScrollStrategy, SpringAnimation, SpringConfig, TestAppContext,
        UniformListScrollHandle, VisualTestContext, WindowHandle, div, img, point, prelude::*, px,
        size, uniform_list,
    };

    use super::*;

    struct AnimationTestView {
        rendered_deltas: Rc<RefCell<Vec<f32>>>,
        animations: Vec<Animation>,
    }

    struct SyncedAnimationTestView {
        show_second: bool,
        first_deltas: Rc<RefCell<Vec<f32>>>,
        second_deltas: Rc<RefCell<Vec<f32>>>,
    }

    struct SpringAnimationTestView {
        target: Pixels,
        initial: Option<Pixels>,
        playback: SpringPlayback,
        rendered_values: Rc<RefCell<Vec<Pixels>>>,
    }

    impl Render for SpringAnimationTestView {
        fn render(&mut self, _window: &mut Window, _cx: &mut Context<Self>) -> impl IntoElement {
            let rendered_values = self.rendered_values.clone();
            let mut animation = SpringAnimation::new(SpringConfig::new(100.0, 2.0, 1.0))
                .to(self.target)
                .with_epsilon(0.01)
                .playback(self.playback);
            if let Some(initial) = self.initial {
                animation = animation.from(initial);
            }
            div().with_spring("spring-animation", animation, move |this, value| {
                rendered_values.borrow_mut().push(value);
                this.left(value)
            })
        }
    }

    impl Render for SyncedAnimationTestView {
        fn render(&mut self, _window: &mut Window, _cx: &mut Context<Self>) -> impl IntoElement {
            let record_deltas = |deltas: Rc<RefCell<Vec<f32>>>| {
                move |this, delta| {
                    deltas.borrow_mut().push(delta);
                    this
                }
            };
            div()
                .size_full()
                .child(div().with_animation(
                    "first-synced-animation",
                    Animation::new(Duration::from_secs(1)).repeat_synced(),
                    record_deltas(self.first_deltas.clone()),
                ))
                .when(self.show_second, |this| {
                    this.child(div().with_animation(
                        "second-synced-animation",
                        Animation::new(Duration::from_secs(1)).repeat_synced(),
                        record_deltas(self.second_deltas.clone()),
                    ))
                })
        }
    }

    impl Render for AnimationTestView {
        fn render(&mut self, _window: &mut Window, _cx: &mut Context<Self>) -> impl IntoElement {
            let rendered_deltas = self.rendered_deltas.clone();
            div().size_full().child(div().with_animations(
                "repeating-animation",
                self.animations.clone(),
                move |this, _, delta| {
                    rendered_deltas.borrow_mut().push(delta);
                    this
                },
            ))
        }
    }

    fn open_test_window(
        cx: &mut TestAppContext,
    ) -> (Rc<RefCell<Vec<f32>>>, WindowHandle<AnimationTestView>) {
        open_test_window_with_animations(cx, vec![one_second().repeat()])
    }

    fn one_second() -> Animation {
        Animation::new(Duration::from_secs(1))
    }

    fn open_test_window_with_animations(
        cx: &mut TestAppContext,
        animations: Vec<Animation>,
    ) -> (Rc<RefCell<Vec<f32>>>, WindowHandle<AnimationTestView>) {
        let rendered_deltas = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.), px(100.)), {
            let rendered_deltas = rendered_deltas.clone();
            move |_, _| AnimationTestView {
                rendered_deltas,
                animations,
            }
        });
        cx.run_until_parked();
        (rendered_deltas, window)
    }

    fn simulate_next_frame<V: Render>(window: &WindowHandle<V>, cx: &mut TestAppContext) -> usize {
        let callback_count = window
            .update(cx, |_, window, cx| window.simulate_next_frame(cx))
            .unwrap();
        cx.run_until_parked();
        callback_count
    }
    // Before parent-animation-element, using .with_animation
    // would not allow chaining .parent after. This is just a
    // build check that we can call div().id().with_animation().child()
    #[test]
    fn test_animation_parent() {
        div()
            .id("id")
            //
            .with_animation(
                "animation",
                Animation::new(Duration::from_secs(1)),
                |el, _t| {
                    //
                    el
                },
            )
            .child(
                //
                div(),
            );
    }

    #[test]
    fn test_spring_animation_parent() {
        div()
            .id("id")
            .with_spring(
                "spring-animation",
                SpringAnimation::new(SpringConfig::new(100.0, 10.0, 1.0))
                    .to(px(10.0))
                    .from(px(0.0)),
                |element, value| element.left(value),
            )
            .child(div());
    }

    #[gpui::test]
    fn test_spring_animation_preserves_velocity_when_retargeted(cx: &mut TestAppContext) {
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(0.0),
                initial: None,
                playback: SpringPlayback::Running,
                rendered_values,
            }
        });
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow(), vec![px(0.0)]);

        window
            .update(cx, |view, _, cx| {
                view.target = px(100.0);
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();

        cx.executor().advance_clock(Duration::from_millis(50));
        assert!(simulate_next_frame(&window, cx) > 0);
        let value_before_retargeting = *rendered_values.borrow().last().unwrap();
        assert!(value_before_retargeting > px(0.0));
        assert!(value_before_retargeting < px(100.0));

        window
            .update(cx, |view, _, cx| {
                view.target = px(0.0);
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();

        cx.executor().advance_clock(Duration::from_millis(5));
        assert!(simulate_next_frame(&window, cx) > 0);
        let value_after_retargeting = *rendered_values.borrow().last().unwrap();
        assert!(value_after_retargeting > value_before_retargeting);
    }

    #[gpui::test]
    fn test_spring_preserves_origin_on_same_timestamp(cx: &mut TestAppContext) {
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(100_000_000.0),
                initial: Some(px(1.0)),
                playback: SpringPlayback::Running,
                rendered_values,
            }
        });
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow(), vec![px(1.0)]);

        assert!(simulate_next_frame(&window, cx) > 0);
        assert_eq!(*rendered_values.borrow(), vec![px(1.0), px(1.0)]);
    }

    #[gpui::test]
    fn test_spring_preserves_fractional_origin_while_paused_and_retargeted(
        cx: &mut TestAppContext,
    ) {
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(1_000_000.0),
                initial: Some(px(0.1)),
                playback: SpringPlayback::Paused,
                rendered_values,
            }
        });
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow(), vec![px(0.1)]);
        assert_eq!(simulate_next_frame(&window, cx), 0);

        cx.executor().advance_clock(Duration::from_millis(50));
        window
            .update(cx, |view, _, cx| {
                view.target = px(10.0);
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow().last().unwrap(), px(0.1));
        assert_eq!(simulate_next_frame(&window, cx), 0);

        window
            .update(cx, |view, _, cx| {
                view.playback = SpringPlayback::Running;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow().last().unwrap(), px(0.1));

        cx.executor().advance_clock(Duration::from_millis(50));
        assert!(simulate_next_frame(&window, cx) > 0);
        let value = *rendered_values.borrow().last().unwrap();
        assert!(value > px(0.1) && value < px(10.0));
    }

    #[gpui::test]
    fn test_spring_settles_at_a_large_target(cx: &mut TestAppContext) {
        struct LargeTarget(Rc<RefCell<Vec<Pixels>>>);

        impl Render for LargeTarget {
            fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
                let rendered_values = self.0.clone();
                let animation = SpringAnimation::new(SpringConfig::new(100.0, 20.0, 1.0))
                    .to(px(10_000.0))
                    .from(px(0.0));
                div().with_spring("spring-animation", animation, move |this, value| {
                    rendered_values.borrow_mut().push(value);
                    this.left(value)
                })
            }
        }

        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| LargeTarget(rendered_values)
        });
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow(), vec![px(0.0)]);

        // The spring comes within its tolerance after about two seconds.
        for _ in 0..300 {
            cx.executor().advance_clock(Duration::from_millis(16));
            if simulate_next_frame(&window, cx) == 0 {
                break;
            }
        }
        assert_eq!(*rendered_values.borrow().last().unwrap(), px(10_000.0));
        assert_eq!(simulate_next_frame(&window, cx), 0);
    }

    #[gpui::test]
    fn test_paused_spring_resumes_with_its_velocity(cx: &mut TestAppContext) {
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(0.0),
                initial: None,
                playback: SpringPlayback::Running,
                rendered_values,
            }
        });
        cx.run_until_parked();

        window
            .update(cx, |view, _, cx| {
                view.target = px(100.0);
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        cx.executor().advance_clock(Duration::from_millis(50));
        assert!(simulate_next_frame(&window, cx) > 0);

        window
            .update(cx, |view, _, cx| {
                view.target = px(0.0);
                view.playback = SpringPlayback::Paused;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        let paused_value = *rendered_values.borrow().last().unwrap();

        cx.executor().advance_clock(Duration::from_millis(500));
        assert!(simulate_next_frame(&window, cx) > 0);
        assert_eq!(*rendered_values.borrow().last().unwrap(), paused_value);
        assert_eq!(simulate_next_frame(&window, cx), 0);

        window
            .update(cx, |view, _, cx| {
                view.playback = SpringPlayback::Running;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        cx.executor().advance_clock(Duration::from_millis(5));
        assert!(simulate_next_frame(&window, cx) > 0);
        assert!(*rendered_values.borrow().last().unwrap() > paused_value);
    }

    #[gpui::test]
    fn test_stopped_spring_resumes_without_velocity(cx: &mut TestAppContext) {
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(0.0),
                initial: None,
                playback: SpringPlayback::Running,
                rendered_values,
            }
        });
        cx.run_until_parked();

        window
            .update(cx, |view, _, cx| {
                view.target = px(1_000_000.0);
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        cx.executor().advance_clock(Duration::from_millis(50));
        assert!(simulate_next_frame(&window, cx) > 0);

        window
            .update(cx, |view, _, cx| {
                view.target = px(0.0);
                view.playback = SpringPlayback::Stopped;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        let stopped_value = *rendered_values.borrow().last().unwrap();

        cx.executor().advance_clock(Duration::from_millis(500));
        assert!(simulate_next_frame(&window, cx) > 0);
        assert_eq!(*rendered_values.borrow().last().unwrap(), stopped_value);
        assert_eq!(simulate_next_frame(&window, cx), 0);

        window
            .update(cx, |view, _, cx| {
                view.target = stopped_value;
                view.playback = SpringPlayback::Running;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow().last().unwrap(), stopped_value);
        assert_eq!(simulate_next_frame(&window, cx), 0);
    }

    #[gpui::test]
    fn test_cancelled_and_completed_springs_resolve_their_endpoints(cx: &mut TestAppContext) {
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(100.0),
                initial: Some(px(20.0)),
                playback: SpringPlayback::Running,
                rendered_values,
            }
        });
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow(), vec![px(20.0)]);

        cx.executor().advance_clock(Duration::from_millis(50));
        assert!(simulate_next_frame(&window, cx) > 0);
        assert!(*rendered_values.borrow().last().unwrap() > px(20.0));

        window
            .update(cx, |view, _, cx| {
                view.playback = SpringPlayback::Cancelled;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow().last().unwrap(), px(20.0));
        assert!(simulate_next_frame(&window, cx) > 0);
        assert_eq!(simulate_next_frame(&window, cx), 0);

        window
            .update(cx, |view, _, cx| {
                view.playback = SpringPlayback::Completed;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        assert_eq!(*rendered_values.borrow().last().unwrap(), px(100.0));
        assert_eq!(simulate_next_frame(&window, cx), 0);
    }

    #[gpui::test]
    fn test_spring_animation_respects_reduced_motion(cx: &mut TestAppContext) {
        cx.update(|cx| cx.set_reduce_motion(true));
        let rendered_values = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.0), px(100.0)), {
            let rendered_values = rendered_values.clone();
            move |_, _| SpringAnimationTestView {
                target: px(100.0),
                initial: None,
                playback: SpringPlayback::Running,
                rendered_values,
            }
        });
        cx.run_until_parked();

        assert_eq!(*rendered_values.borrow(), vec![px(100.0)]);
        assert_eq!(simulate_next_frame(&window, cx), 0);
    }

    #[gpui::test]
    fn test_repeating_animation_schedules_animation_frames(cx: &mut TestAppContext) {
        let (rendered_deltas, window) = open_test_window(cx);

        assert_eq!(rendered_deltas.borrow().len(), 1);

        for expected_frames in 2..=3 {
            assert_eq!(simulate_next_frame(&window, cx), 1);
            assert_eq!(rendered_deltas.borrow().len(), expected_frames);
        }
    }

    /// Whether a window keeps rendering once everything that is already scheduled is over.
    fn keeps_rendering(renders: &Cell<usize>, cx: &mut VisualTestContext) -> bool {
        for _ in 0..2 {
            renders.set(0);
            for _ in 0..20 {
                cx.executor().advance_clock(Duration::from_millis(10));
                cx.update(|window, cx| window.simulate_next_frame(cx));
            }
        }
        renders.get() > 0
    }

    #[gpui::test]
    fn animations_inside_a_hidden_parent_do_not_redraw_the_window(cx: &mut TestAppContext) {
        struct View {
            panel: fn(Div) -> Div,
            image: Arc<RenderImage>,
            renders: Rc<Cell<usize>>,
        }

        impl Render for View {
            fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
                self.renders.set(self.renders.get() + 1);
                let repeat = one_second().repeat();
                let spring = SpringAnimation::new(SpringConfig::new(1., 0.1, 1.));
                (self.panel)(div())
                    .child(div().with_animation("spin", repeat.clone(), |this, _| this))
                    .child(div().with_animation("blink", repeat.with_steps(20), |this, _| this))
                    .child(div().with_spring(
                        "slide",
                        spring.to(px(100.)).from(px(0.)),
                        |this, x| this.left(x),
                    ))
                    .child(img(self.image.clone()).id("image"))
            }
        }

        let frames = [0, 1].map(|shade| {
            ImageFrame::from_bgra(1, 1, vec![shade, 0, 0, 255], Duration::from_millis(50)).unwrap()
        });
        let renders = Rc::new(Cell::new(0));
        let (view, cx) = cx.add_window_view(|_, _| View {
            panel: |panel| panel,
            image: Arc::new(RenderImage::from_frames(frames)),
            renders: renders.clone(),
        });
        cx.update(|window, _| window.activate_window());

        for (panel, animates) in [
            ((|panel| panel) as fn(Div) -> Div, true),
            (|panel| panel.hidden(), false),
            // Its contents can still move the elements around it.
            (|panel| panel.invisible(), true),
        ] {
            view.update(cx, |view, cx| {
                view.panel = panel;
                cx.notify();
            });
            assert_eq!(keeps_rendering(&renders, cx), animates);
        }
    }

    #[gpui::test]
    fn an_animated_list_row_does_not_redraw_the_window_once_scrolled_away(cx: &mut TestAppContext) {
        struct View {
            scroll_handle: UniformListScrollHandle,
            renders: Rc<Cell<usize>>,
        }

        impl Render for View {
            fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
                self.renders.set(self.renders.get() + 1);
                uniform_list("rows", 100, move |range, _, _| {
                    range
                        .map(|ix| {
                            let spin =
                                div().with_animation("spin", one_second().repeat(), |this, _| this);
                            div().h(px(10.)).children((ix == 0).then_some(spin))
                        })
                        .collect()
                })
                .track_scroll(&self.scroll_handle)
                .h(px(50.))
            }
        }

        let renders = Rc::new(Cell::new(0));
        let scroll_handle = UniformListScrollHandle::new();
        let (view, cx) = cx.add_window_view(|_, _| View {
            scroll_handle: scroll_handle.clone(),
            renders: renders.clone(),
        });
        // The list lays out its first row in every frame to measure it.
        for (first_row, animates) in [(0, true), (50, false), (0, true)] {
            scroll_handle.scroll_to_item_strict(first_row, ScrollStrategy::Top);
            view.update(cx, |_, cx| cx.notify());
            assert_eq!(keeps_rendering(&renders, cx), animates);
        }
    }

    #[gpui::test]
    fn an_animated_image_does_not_redraw_the_window_while_scrolled_out_of_view(
        cx: &mut TestAppContext,
    ) {
        struct View {
            image: Arc<RenderImage>,
            renders: Rc<Cell<usize>>,
        }

        impl Render for View {
            fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
                self.renders.set(self.renders.get() + 1);
                div()
                    .id("scroll")
                    .h(px(100.))
                    .overflow_y_scroll()
                    .child(div().h(px(200.)))
                    .child(img(self.image.clone()).id("image"))
                    .child(div().h(px(200.)))
            }
        }

        let frames = [0, 1].map(|shade| {
            ImageFrame::from_bgra(1, 1, vec![shade, 0, 0, 255], Duration::from_millis(50)).unwrap()
        });
        let renders = Rc::new(Cell::new(0));
        let (_, cx) = cx.add_window_view(|_, _| View {
            image: Arc::new(RenderImage::from_frames(frames)),
            renders: renders.clone(),
        });
        cx.update(|window, _| window.activate_window());

        for (scroll_by, animates) in [(0., false), (-150., true), (150., false)] {
            cx.simulate_event(ScrollEvent {
                position: point(px(10.), px(10.)),
                delta: ScrollDelta::Pixels(point(px(0.), px(scroll_by))),
                ..Default::default()
            });
            assert_eq!(keeps_rendering(&renders, cx), animates);
        }
    }

    #[gpui::test]
    fn an_animated_image_with_no_visible_area_stops_redrawing(cx: &mut TestAppContext) {
        struct View {
            width: Pixels,
            height: Pixels,
            image: Arc<RenderImage>,
            renders: Rc<Cell<usize>>,
        }

        impl Render for View {
            fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
                self.renders.set(self.renders.get() + 1);
                div().size_full().child(
                    img(self.image.clone())
                        .id("animation")
                        .absolute()
                        .left(px(10.))
                        .top(px(10.))
                        .w(self.width)
                        .h(self.height)
                        .debug_selector(|| "animation".into()),
                )
            }
        }

        let frames = [0, 1].map(|shade| {
            ImageFrame::from_bgra(1, 1, vec![shade, 0, 0, 255], Duration::from_millis(50)).unwrap()
        });
        let renders = Rc::new(Cell::new(0));
        let (view, cx) = cx.add_window_view(|_, _| View {
            width: px(16.),
            height: px(16.),
            image: Arc::new(RenderImage::from_frames(frames)),
            renders: renders.clone(),
        });
        cx.update(|window, _| window.activate_window());

        let mut rendering = Vec::new();
        for (width, height) in [(16., 16.), (0., 16.), (16., 0.), (16., 16.)] {
            view.update(cx, |view, cx| {
                view.width = px(width);
                view.height = px(height);
                cx.notify();
            });
            rendering.push(keeps_rendering(&renders, cx));
            if cfg!(debug_assertions) {
                let actual = cx.debug_bounds("animation").expect("image was laid out");
                assert_eq!(actual.origin, point(px(10.), px(10.)));
                assert_eq!(actual.size, size(px(width), px(height)));
            }
        }
        assert_eq!(rendering, [true, false, false, true]);
    }

    #[gpui::test]
    fn repeating_animation_keeps_subframe_precision_after_days(cx: &mut TestAppContext) {
        let (deltas, window) = open_test_window(cx);
        cx.executor()
            .advance_clock(Duration::from_secs(4 * 24 * 60 * 60));
        for _ in 0..2 {
            cx.executor().advance_clock(Duration::from_millis(16));
            simulate_next_frame(&window, cx);
        }
        assert_eq!(*deltas.borrow(), [0.0, 0.016, 0.032]);
    }

    #[gpui::test]
    fn test_max_fps_schedules_timer_driven_frames(cx: &mut TestAppContext) {
        // Synced, so the deltas follow the test scheduler's clock rather than wall time.
        let capped = one_second().repeat_synced().with_max_fps(10.0);
        let (rendered_deltas, window) = open_test_window_with_animations(cx, vec![capped]);

        // The test scheduler's clock jitters forward slightly on each poll,
        // so compare against expectations loosely.
        let assert_deltas_approx_eq = |expected: &[f32]| {
            let actual = rendered_deltas.borrow();
            assert_eq!(actual.len(), expected.len(), "deltas: {actual:?}");
            for (actual, expected) in actual.iter().zip(expected) {
                assert!(
                    (actual - expected).abs() < 1e-2,
                    "expected {expected}, got {actual}"
                );
            }
        };

        assert_deltas_approx_eq(&[0.0]);

        // No per-frame callback is scheduled; re-renders are timer-driven.
        assert_eq!(simulate_next_frame(&window, cx), 0);
        assert_deltas_approx_eq(&[0.0]);

        cx.executor().advance_clock(Duration::from_millis(105));
        cx.run_until_parked();
        assert_deltas_approx_eq(&[0.0, 0.105]);

        cx.executor().advance_clock(Duration::from_millis(105));
        cx.run_until_parked();
        assert_deltas_approx_eq(&[0.0, 0.105, 0.21]);
    }

    #[gpui::test]
    fn capped_oneshot_stops_on_its_last_frame(cx: &mut TestAppContext) {
        let (deltas, _window) =
            open_test_window_with_animations(cx, vec![one_second().with_max_fps(2.)]);

        cx.executor().advance_clock(Duration::from_secs(2));
        cx.run_until_parked();
        assert_eq!(*deltas.borrow(), [0.0, 0.5, 1.0]);
    }

    #[gpui::test]
    fn capped_oneshot_hands_off_at_its_deadline(cx: &mut TestAppContext) {
        let chain = vec![one_second().with_max_fps(1.), one_second()];
        let (deltas, window) = open_test_window_with_animations(cx, chain);

        cx.executor().advance_clock(Duration::from_secs(1));
        cx.run_until_parked();
        assert_eq!(*deltas.borrow(), [0.0, 1.0]);
        assert_eq!(simulate_next_frame(&window, cx), 1);
        assert_eq!(*deltas.borrow(), [0.0, 1.0, 0.0]);
    }

    #[gpui::test]
    fn test_capped_animation_hands_off_without_its_cap(cx: &mut TestAppContext) {
        // One render every two seconds, then two a second.
        let chain = [0.5, 2.0].map(|max_fps| one_second().with_max_fps(max_fps));
        let (deltas, window) = open_test_window_with_animations(cx, chain.to_vec());
        // The first animation finishes on a render that its cap didn't schedule.
        cx.executor().advance_clock(Duration::from_millis(1750));
        window.update(cx, |_, _, cx| cx.notify()).unwrap();
        // The second starts on the next frame, and its cap counts from there.
        assert_eq!(simulate_next_frame(&window, cx), 1);
        cx.executor().advance_clock(Duration::from_millis(500));
        cx.run_until_parked();
        assert_eq!(*deltas.borrow(), [0.0, 1.0, 0.0, 0.5]);
    }

    #[gpui::test]
    fn test_sooner_cap_replaces_the_pending_one(cx: &mut TestAppContext) {
        let capped = |max_fps| vec![one_second().with_max_fps(max_fps)];
        let (deltas, window) = open_test_window_with_animations(cx, capped(0.1));

        // Four renders a second from 250 ms on must not wait for the ten-second one.
        cx.executor().advance_clock(Duration::from_millis(250));
        window
            .update(cx, |view, _, _| view.animations = capped(4.0))
            .unwrap();
        window.update(cx, |_, _, cx| cx.notify()).unwrap();
        cx.executor().advance_clock(Duration::from_millis(125));
        // Rendering again before the next capped render neither moves it nor adds another.
        window.update(cx, |_, _, cx| cx.notify()).unwrap();
        cx.executor().advance_clock(Duration::from_millis(250));
        cx.run_until_parked();
        assert_eq!(*deltas.borrow(), [0.0, 0.25, 0.375, 0.5]);
    }

    #[gpui::test]
    fn test_synced_steps_render_once_each(cx: &mut TestAppContext) {
        // Mount 30 ms into a step, after months on the shared clock. A seventh of a
        // second isn't a whole number of nanoseconds, and floats misplace its steps.
        let uptime = Duration::from_secs(300 * 24 * 60 * 60) + Duration::from_millis(30);
        cx.executor().advance_clock(uptime);
        let sevenths = one_second().repeat_synced().with_steps(7);
        let (rendered_deltas, window) = open_test_window_with_animations(cx, vec![sevenths]);
        assert_eq!(simulate_next_frame(&window, cx), 0);

        // Rendering again within a step doesn't schedule the next step twice.
        window.update(cx, |_, _, cx| cx.notify()).unwrap();
        cx.executor().advance_clock(Duration::from_secs(1));
        cx.run_until_parked();
        let steps = [0, 0, 1, 2, 3, 4, 5, 6, 0].map(|step| step as f32 / 7.0);
        assert_eq!(*rendered_deltas.borrow(), steps);
    }

    #[gpui::test]
    fn test_steps_finish_and_repeat_on_time(cx: &mut TestAppContext) {
        let quarters = one_second().with_steps(4);
        // A cap has no effect on a stepped animation, or on when the next one starts.
        let capped = one_second().with_max_fps(0.1);
        let chain = vec![quarters.clone().with_max_fps(0.1), capped];
        let (chained, window) = open_test_window_with_animations(cx, chain);
        let (repeating, _window) = open_test_window_with_animations(cx, vec![quarters.repeat()]);

        cx.executor().advance_clock(Duration::from_millis(1500));
        cx.run_until_parked();
        assert_eq!(*chained.borrow(), [0.0, 0.25, 0.5, 0.75, 1.0]);
        assert_eq!(*repeating.borrow(), [0.0, 0.25, 0.5, 0.75, 0.0, 0.25, 0.5]);

        // The next animation takes over on the next frame, half a second in.
        assert_eq!(simulate_next_frame(&window, cx), 1);
        assert_eq!(chained.borrow().last(), Some(&0.5));
    }

    #[gpui::test]
    fn test_sooner_step_replaces_the_pending_one(cx: &mut TestAppContext) {
        let slow = vec![one_second().repeat().with_steps(1)];
        let (rendered_deltas, window) = open_test_window_with_animations(cx, slow);

        // Ten steps a second from 100 ms on must not wait for the one-second step.
        cx.executor().advance_clock(Duration::from_millis(100));
        let fast = vec![one_second().repeat().with_steps(10)];
        window
            .update(cx, |view, _, cx| {
                view.animations = fast;
                cx.notify();
            })
            .unwrap();
        cx.executor().advance_clock(Duration::from_millis(100));
        // Rendering again within the new step doesn't schedule the next one twice.
        window.update(cx, |_, _, cx| cx.notify()).unwrap();
        cx.executor().advance_clock(Duration::from_millis(100));
        cx.run_until_parked();
        assert_eq!(*rendered_deltas.borrow(), [0.0, 0.1, 0.2, 0.2, 0.3]);
    }

    #[gpui::test]
    fn test_chain_can_get_shorter_after_a_hand_off(cx: &mut TestAppContext) {
        let chain = vec![one_second(), one_second()];
        let (rendered_deltas, window) = open_test_window_with_animations(cx, chain);
        cx.executor().advance_clock(Duration::from_millis(1500));
        assert_eq!(simulate_next_frame(&window, cx), 1);

        cx.executor().advance_clock(Duration::from_millis(250));
        window
            .update(cx, |view, _, cx| {
                view.animations = vec![one_second()];
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        assert_eq!(rendered_deltas.borrow().last(), Some(&0.25));
    }

    #[gpui::test]
    fn test_empty_animation_chain_skips_the_animator_and_resets_time(cx: &mut TestAppContext) {
        let (deltas, window) = open_test_window_with_animations(cx, Vec::new());
        assert!(deltas.borrow().is_empty());
        assert_eq!(simulate_next_frame(&window, cx), 0);

        let set_chain = |cx: &mut TestAppContext, animations| {
            window
                .update(cx, |view, _, cx| {
                    view.animations = animations;
                    cx.notify();
                })
                .unwrap();
            cx.run_until_parked();
        };
        set_chain(cx, vec![one_second().with_max_fps(2.)]);
        cx.executor().advance_clock(Duration::from_millis(250));
        set_chain(cx, Vec::new());
        assert_eq!(*deltas.borrow(), [0.0]);
        assert_eq!(simulate_next_frame(&window, cx), 0);

        set_chain(cx, vec![one_second().with_max_fps(2.)]);
        cx.executor().advance_clock(Duration::from_millis(500));
        cx.run_until_parked();
        assert_eq!(*deltas.borrow(), [0.0, 0.0, 0.5]);
    }

    #[gpui::test]
    fn test_zero_duration_animation_renders_once(cx: &mut TestAppContext) {
        let instant = || Animation::new(Duration::ZERO);
        for (animation, expected) in [
            (instant(), 1.0),
            (instant().with_steps(4), 1.0),
            (instant().with_max_fps(10.), 1.0),
            (instant().repeat(), 0.0),
            (instant().repeat_synced(), 0.0),
            (instant().repeat().with_max_fps(10.), 0.0),
        ] {
            let (rendered_deltas, window) = open_test_window_with_animations(cx, vec![animation]);
            assert_eq!(*rendered_deltas.borrow(), [expected]);
            assert_eq!(simulate_next_frame(&window, cx), 0);

            cx.executor().advance_clock(Duration::from_millis(105));
            cx.run_until_parked();
            assert_eq!(*rendered_deltas.borrow(), [expected]);
        }
    }

    #[gpui::test]
    fn test_zero_duration_animation_hands_off_to_the_next(cx: &mut TestAppContext) {
        let (rendered_deltas, window) = open_test_window_with_animations(
            cx,
            vec![Animation::new(Duration::ZERO), one_second()],
        );
        assert_eq!(*rendered_deltas.borrow(), vec![1.0]);

        assert!(simulate_next_frame(&window, cx) > 0);
        cx.executor().advance_clock(Duration::from_millis(500));
        assert!(simulate_next_frame(&window, cx) > 0);
        assert_eq!(*rendered_deltas.borrow(), vec![1.0, 0.0, 0.5]);
    }

    #[gpui::test]
    fn test_synced_animations_share_phase_across_elements(cx: &mut TestAppContext) {
        let first_deltas = Rc::new(RefCell::new(Vec::new()));
        let second_deltas = Rc::new(RefCell::new(Vec::new()));
        let window = cx.open_window(size(px(100.), px(100.)), {
            let first_deltas = first_deltas.clone();
            let second_deltas = second_deltas.clone();
            move |_, _| SyncedAnimationTestView {
                show_second: false,
                first_deltas,
                second_deltas,
            }
        });
        cx.run_until_parked();

        assert_eq!(*first_deltas.borrow(), vec![0.0]);

        cx.executor().advance_clock(Duration::from_millis(250));
        simulate_next_frame(&window, cx);
        assert_eq!(*first_deltas.borrow(), vec![0.0, 0.25]);

        // The second element mounts a quarter through the cycle, yet renders
        // the shared phase rather than starting at zero.
        window
            .update(cx, |view, _, cx| {
                view.show_second = true;
                cx.notify();
            })
            .unwrap();
        cx.run_until_parked();
        cx.executor().advance_clock(Duration::from_millis(250));
        simulate_next_frame(&window, cx);

        assert_eq!(*second_deltas.borrow().last().unwrap(), 0.5);
        assert_eq!(
            *first_deltas.borrow().last().unwrap(),
            *second_deltas.borrow().last().unwrap()
        );
        assert!(second_deltas.borrow().iter().all(|delta| *delta > 0.0));

        // The phase wraps around each full cycle.
        cx.executor().advance_clock(Duration::from_millis(2250));
        simulate_next_frame(&window, cx);
        assert_eq!(*first_deltas.borrow().last().unwrap(), 0.75);

        // Sub-second precision survives months of uptime: converting the raw
        // elapsed time to f32 would round 0.25 away entirely.
        cx.executor()
            .advance_clock(Duration::from_secs(300 * 24 * 60 * 60) + Duration::from_millis(500));
        simulate_next_frame(&window, cx);
        assert_eq!(*first_deltas.borrow().last().unwrap(), 0.25);
    }

    #[gpui::test]
    fn test_reduce_motion_renders_single_static_frame(cx: &mut TestAppContext) {
        cx.update(|cx| cx.set_reduce_motion(true));
        let (rendered_deltas, window) = open_test_window(cx);

        assert_eq!(*rendered_deltas.borrow(), vec![0.0]);

        assert_eq!(simulate_next_frame(&window, cx), 0);
        assert_eq!(*rendered_deltas.borrow(), vec![0.0]);
    }
}
