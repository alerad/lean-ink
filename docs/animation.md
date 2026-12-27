# Animation

An animation is a function. Choose its duration, frame rate and camera when
you play or export it, not when you prove something about it.

```lean
import Ink
open Ink

def travel := tween (⟨-2,0⟩ : Point ℚ) ⟨2,0⟩
def slider := travel.smoothstep.map fun p => (point p).red.label "P"
#animate slider with {duration := 4, fps := 25, playback := .pingPong}
```

![A labeled red point P easing smoothly back and forth horizontally](assets/slider.gif)

Run `lake build Ink`, then open [the examples](../Tests/Animation.lean)
in Lean and put the cursor on a `#animate` command. Press Play, scrub or step
through frames. Click a mark to pin it, Shift-click to add another, drag to
pan, and use Reset to start over. The player mounts one frame at a time but
precomputes all of them, so start with short clips.

| Example | Try this |
| --- | --- |
| `wheel` | Compare the rational orbit proof with the eased motion. |
| `curve` | Hide the two interpolation layers to see the traced cubic. |
| `midpoint` | Step through the five captions at your own pace. |
| `dissection` | Compare the 5-by-5 gap with the 3-by-3 and 4-by-4 gaps. The determinant proof concerns each moving triangle, not non-overlap in transit. |
| `graph` | Pin M, then scrub past halfway. Its mark changes order but its coordinates, dependencies and theorem follow the reference. |

## Building motions

`Motion T α` means `T → α`. `Animation α` uses `Ink.Time`, the rational
interval [0,1]. Use `Animation.ofFn` for a function of ℚ, or give that function
directly to `#animate`. Map arbitrary states to drawings. Tween numeric
parameters, points or pairs rather than asking Ink to guess how marks match.

* Combine synchronized states with `Animation.zipWith`, or overlay figures with
  pointwise `+`. Chain two equal halves with `thenA`; use `Animation.sequence`
  for a list of positive relative weights paired with clips. It returns
  `Except String (Animation α)`. The next clip owns a shared boundary.
* Use `retime` with `Easing.easeIn`, `easeOut`, `smoothstep`, `smootherstep`,
  `reverse` or `pingPong`. Use `delay` and `hold` for fractions of the total
  interval, `slice` for a subinterval, and `repeatN` to repeat.
* `a.Always P` quantifies over all normalized rational times. Retiming preserves
  this property. A figure's `sweptSupport` includes its mathematical centerlines
  and points, not labels or stroke thickness. Retiming gives a subset; equality
  follows for surjective retimings. Sampling does not prove continuity.
* `Animation.trace` samples a moving point into a polyline. `Animation.reveal`
  gives the empty state and each successive prefix equal time. Use at least
  one more frame than marks to see every state in a loop. For a continuous parameter use `grow` for a segment,
  `drawCubic` for an exact subcurve, or `sweep` for a circle (chords until the exact final circle).
* Use a `Timeline` of values, seconds and captions for discrete presentations.
  For cumulative drawings see [the storyboard example](../Tests/Sampling.lean):
  `appear` and `caption` change state; `wait` and `drawOver` consume seconds.

The proof `Animation.sweptSupport_drawCubic` identifies the union over all
rational times with the rational cubic. Retiming preserves pointwise properties
but can shrink this union: `Easing.easeIn_not_surjective` shows that squaring
rational time skips 1/2.

For a rational figure, `Animation.sweptRealSupport` instead takes all **real**
points of each frame, still at rational times. For instance, the circle
x² + y² = 3 has no rational points but its real support contains (√3,0).
To quantify over **real time** too, specify a `RealAnimation (Figure ℝ)`
and use `Motion.swept a Figure.support`. `RealAnimation.swept_retime` proves
equality for continuous endpoint-preserving scalar easings (including
`swept_easeIn` and `swept_smoothstep`). `restrict` is mathematical, not a
renderer. Supply executable rational frames and prove agreement at
`Time.toReal t` to get `sweptRealSupport_subset`; see [Sampling](../Tests/Sampling.lean).
No extension to irrational times is assumed for arbitrary programs.

`sweep` approximates constant angular speed with a rational approximation
to the half-angle tangent; vertices remain exactly on the circle.

## Timing and framing

The player and writers share `Animation.plan`. The player materializes the frames
with `prepare`; writers evaluate them as needed. Shared framing of functional
animations takes a bounds pass first. Storyboards build an explicit timeline. For a function, the number of
frames is duration × fps rounded up, with equal dwell times. Both must be
positive. A single frame samples zero (a one-frame storyboard clip uses its final state). For N > 1, `.once` samples i/(N−1),
`.loop` (default) samples i/N, and `.pingPong` spends one cycle going out and
back without repeating the turn. Odd counts give the return one extra interval.
Timelines use their own durations; ping-pong appends the interior in reverse.
Their displayed t is normalized by frame index, not dwell time.

The default `.auto` fits sampled geometry once, except that a scene with
explicit bounds or non-unit zoom keeps its own camera. Choose `.shared`
to override those settings and lock every frame to the same fit. Arc fitting
uses endpoints and the cardinal extrema on the selected arc. The projected
arc warning allows a relative squared-radius error of one part per million;
`CircularArc.Valid` remains exact. Camera fitting is not
a containment proof. Use `camera := .fixed ((-3,-2),(3,2))` for known bounds,
`.animated boxes` for a moving window, or `.perFrame` to respect each scene's
own settings. Other Drawable values use their own canvas. Give marks stable
`.ref` values for tracking, not indices. Inspection is player-only.
Animated SVG fits the largest frame dimensions, including sheets and panels.
If any cue has a caption, exports reserve a 28 px footer throughout.
Set `captions := false` to omit it. Native PNG uses small uppercase bitmap
letters, digits and basic punctuation (other characters become “?”); use
the default color backend for Unicode and mixed case.

## Export

```lean
#eval writeAnimatedSvg "out/slider.svg" slider {playback := .pingPong}
#eval writeGif "out/slider.gif" slider {playback := .pingPong}
#eval writeMp4 "out/slider.mp4" slider {fps := 60, playback := .pingPong}
```

Animated SVG uses discrete visibility changes and needs no encoder. File size
scales with frame count. `writeFrames` writes numbered PNGs and returns exact
durations. Color PNGs use `rsvg-convert` for labels and color; choose
`backend := .native` for grayscale geometry without figure labels.
GIF and MP4 centre each frame without rescaling on the common canvas sized to the maximum width and height,
then use temporary PNGs and FFmpeg (libx264 for MP4). GIF timing is in
centiseconds; 25 fps works well. Unequal holds are rounded cumulatively to
video frames. The default `.preserveDuration` may skip short observations
(at least one frame in total). With `.once`, the last observation gets the
last tick even if its duration rounds to zero. Choosing
`quantization := .preserveObservations` keeps
at least one frame per observation and can extend the video. MP4 stores one cycle, not a loop flag.

Run `lake env lean --run Tests/Animation.lean` to generate the five GIFs, an
animated SVG and an MP4 in `out/`. Normal elaboration does not run the encoders.

## Compass strokes

```lean
import Ink
open Ink Ink.Animation

def exampleArc : CircularArc ℚ :=
  ⟨⟨⟨0,0⟩,1⟩, ⟨1,0⟩, ⟨0,1⟩, .counterclockwise⟩

def stroke := sweepArc exampleArc + (followArc exampleArc).map (fun p => (point p).red)
#animate stroke with {playback := .once}
#animate sweepCircle exampleArc.circle exampleArc.start .clockwise with {playback := .once}

example (t : Time) : exampleArc.On (followArc exampleArc t) :=
  followArc_on exampleArc (by norm_num [CircularArc.Valid, Circle.On, dist2, exampleArc]) t
```

![A quarter-circle arc sweeping counterclockwise from (1, 0) to (0, 1) led by a red point](assets/compass-arc.gif)

`followArc` moves a point; `sweepArc` draws a single growing circular arc.
For a valid arc, `Animation.sweepArc_support_subset` puts each frame inside
the chosen arc. The final frame contains the entire arc, so
`Animation.sweptSupport_sweepArc` gives
`(sweepArc a).sweptSupport = (draw a).support`. This is a statement about
accumulated strokes, not about the range of the moving point.

The endpoint interpolates between the starting tangent and the chord, not at uniform
angular speed. The complementary arc takes the other route. Use `.once`
to include the exact final state, or hold the end for loops.

`followCircle c p dir` and `sweepCircle c p dir` take a starting point
on the circle (default direction counterclockwise). This avoids needing
a square root: for squared radius 2 about the origin, use (1,1).
For a circle without a rational point, work in a larger ordered field and
project for display. Both semicircles use rational timing, and the finished
figure uses the original `c`. Unlike the older chord-based `sweep`, these
operations never polygonize mathematical strokes. See [Arcs](../Tests/Arcs.lean).

## One construction, several explanations

A `Plan R` groups steps into alternative compact and detailed explanations.
See [the two bisectors](../Tests/Plan.lean) for a complete example.

- `p.resolve .overview` selects compact branches and hides guides.
- `p.resolve .guided` opens one level. `p.resolve .full` has no depth limit.
- `p.resolve (.expand "inner")` opens the path to the named group, even
  inside a compact branch. Explicit ancestor choices win; unreachable,
  duplicate or unknown requests return errors.
- `p.resolve (.focusOn "inner")` keeps the target and faint stills of earlier
  prerequisite steps in original order. It follows only selected branches.
  If a producer must be expanded, add its override. Pass external inputs
  as the last argument, e.g. `p.resolve (.focusOn "inner") ["A"]`.
  For optional order and export checks, use `resolved.tree.lint ["A"]`.

Resolution returns `Except String (ResolvedPlan R)`. The result carries the
guide policy and has no alternative branches. Use `resolved.compile` or
`p.compile scope` to get an `Except String (CompiledPlan R)`. Reuse its
`finalDrawing`, `totalDuration`, `toStoryboard` and `toSceneTimeline fps`.
All three plan types are animation sources. Raw plans default to full detail.

Each group and the root own their guides. A plain sequence does not retire
guides. Hiding omits guide clips; keeping applies the requested absolute
opacity once from first appearance; retirement fades from the existing
opacity and ends on the persistent drawing. Empty playback is an error.

### What survives a change of depth?

`Plan.exportedGeometry` observes ordered (reference, geometry) pairs on
non-guide marks at step completion. Groups publish only listed references.
`Plan.Coherent` requires those references to exist and both branches to agree
recursively. `Plan.resolve_preserves_exports` then proves the same observation
for every successful non-focused resolution. It does not certify intermediate
frames, renderer output, or that an author chose the right specification.
Use lawful reference equality. A `Prefab` links a theorem; a `CertifiedPlan`
requires a proof about the plan itself. See `midpoint_contract` in the tests:
reusing the same reference for a different point fails the contract.

## Loci and dragging

Follow a circle of radius two. The red trace belongs to the midpoint of
the moving radius. Drag the free endpoint in the second view to see which
incidences still hold off the circle.

```lean
import Ink
open Ink

def origin : Point ℚ := ⟨0,0⟩
def rim : Circle ℚ := ⟨origin,4⟩
def midpointOfRadius (p : Point ℚ) := origin.lerp p (1/2)
def moving := Animation.followCircle rim ⟨2,0⟩
def diagram (p : Point ℚ) :=
  draw rim + Ink.segment origin p + point p + (point (midpointOfRadius p)).red
def sweep : Animation (Figure ℚ) :=
  let trace := locus midpointOfRadius moving 64
  fun t => diagram (moving t) + (trace t).red
#animate sweep

def free : Draggable where
  initial := ⟨2,0⟩
  draw := diagram
  checks p := [("On circle", decide (rim.On p)),
               ("Collinear", decide (Col origin p (midpointOfRadius p)))]
#drag free
```

`locus_on` proves incidence at every time, not along the straight chords
between samples. See [the midpoint proof](../Tests/Interactions.lean).
`#drag` uses a fixed square camera (default −5 to 5). Pointer positions snap
to tenths of a viewBox pixel. Lean converts those integers to rational world
coordinates and reruns the drawing and checks. These are the checks you
supply, not an automatic proof for every position. Dragging does not edit source.

## Inversion and morphs

```lean
import Ink
open Ink

def invCircle : Circle ℚ := ⟨⟨0,0⟩,4⟩
def inverted : Animation (Figure ℚ) := fun t =>
  let source := lineABC (1 : ℚ) 0 (1+t.val)
  draw invCircle + source + ((source.invert invCircle).getD 0).red
#animate inverted

def before := (point (⟨-2,0⟩ : Point ℚ)).ref "P" + (draw invCircle).ref "rim"
def after := (point (⟨2,1⟩ : Point ℚ)).ref "P"
#animate morph before after
```

`Circle.invertPoint` rejects zero power or zero squared distance (including
isotropic offsets). `Circle.inverse_inverse` proves involution on the valid
domain. `invertLine` and `invertCircle` return optional generalized circles:
these are supporting equations, not a claim that every point, notably the
pole, has a preimage. The formulas work over fields; cases requiring division
by two or a nonzero line normal can fail. `Geometry.invert` is separate from
kind-preserving transforms. `Figure.invert` preserves styles and references
and returns `none` for the entire figure on failure or an unsupported mark
(segment, ray, arc or cubic).

`morph` pairs marks in source order with the first unused compatible
target sharing any reference. It interpolates points, segment and ray
endpoints, cubic controls, line coefficients (aligning normals), circle
centers and squared radii, widths, point radii and opacity. Discrete
properties such as color and label switch halfway. Changing arcs,
incompatible kinds and unmatched or anonymous marks crossfade. Both
endpoint figures are returned exactly, including drawing order.

[Docs index](README.md)
