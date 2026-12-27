# Practical recipes

## Inspect a point and its dependencies

Open [Explore.lean](examples/Explore.lean). Hover over the red point, then click it to pin the reference. Toggle the guide layer. The second view shows the dependency graph you supplied.

```lean
import Ink.Widget
open Ink

inductive Tag where
  | guide | tip
  deriving BEq, Repr

def guide : Circle ℚ := ⟨⟨0, 0⟩, 1⟩
def p : Point ℚ := ⟨3/5, 4/5⟩

theorem tip_on_guide : guide.On p := by
  norm_num [guide, p, Circle.On, dist2]

def sceneForInspection :=
  let d := ((draw guide).gray.layer "Guide").ref Tag.guide +
           (draw p).red.ref Tag.tip
  d.scene |>.describe Tag.tip "P = (3/5, 4/5) lies on the guide"
          |>.dependsOn Tag.tip [Tag.guide]
          |>.evidence Tag.tip ``tip_on_guide

#explore sceneForInspection
#explore sceneForInspection.graph
```

![The gray guide circle and red point P beside their dependency graph linking tip to guide](assets/explore-scene.svg)

A reference identifies a logical object. Several marks can share one. The edges come from `dependsOn`. The declaration displayed by `evidence` is a link you chose. The widget does not check its applicability to this point.

## Compare a stroke with two shorter strokes

Open [Compare.lean](examples/Compare.lean). The two constructions have different histories. Ask whether they cover the same real points.

```lean
import Ink.Construction.Compose
open Ink

def whole : Ink.Term := .seg (0, 0) (1, 0)
def parts : Ink.Term :=
  .overlay (.seg (0, 0) (1/2, 0)) (.seg (1/2, 0) (1, 0))

example : whole.support = parts.support := by
  apply Term.support_eq_of_drawsSame
  decide +kernel
```

The checker splits a segment at candidate endpoints. Try replacing the second start with (3/4, 0). The gap defeats the proof. In general, a failed check is inconclusive. A cubic and its exact subdivision can also fail this check.

## Check an imported path

[SvgProof.lean](examples/SvgProof.lean) uses a literal path. For a full document use `Icon.readSvg` and inspect `Imported.notes` before trusting the result. Inline style overrides presentation attributes. The importer skips cyclic references and bounds expansion at 100,000 visits and depth 64. A successful `toTerm?` gives you an outline to reason about, not a proof about the original document’s appearance.

## Export a movie

Append one command at a time to [First.lean](examples/First.lean). Each `#eval` writes a file when Lean evaluates it.

```lean
#eval writeSvg "out/still.svg" (viewAt (tip (Time.clamp (1/2))))
#eval writeAnimatedSvg "out/arc.svg" movie { playback := .pingPong }
#eval writeMp4 "out/arc.mp4" movie {
  duration := 3, fps := 30, playback := .once, style := { size := 720 } }
```

| Output | Requirements |
| --- | --- |
| `writeSvg`, `writeAnimatedSvg` | Lean only. Animated SVG stores discrete vector frames |
| `writePng` | Lean only. Native grayscale with bundled labels |
| `writeColorPng` | `rsvg-convert` on PATH |
| `writeFrames` | Returns rational durations. Default backend uses `rsvg-convert` |
| `writeGif`, `writeMp4` | FFmpeg plus `rsvg-convert` by default. Choose `backend := .native` for grayscale without librsvg |

Use `.once` for an endpoint you need to see. For a plain animation, a one-frame schedule samples the start. Give it at least two observations. Loop playback omits the duplicate end of a cycle. A storyboard sets duration per clip. A timeline uses its own frame durations.

## Keep two views aligned

Use `#explore (stages [("Start", viewAt A), ("Finish", viewAt B)])` in the first example. The views share a window. For a movie, set `camera := .fixed ((-2,-2),(2,2))` to lock the world coordinates.

![Start and Finish views of the semicircle construction rendered side by side in a shared coordinate window](assets/stages.svg)

[Docs index](README.md)
