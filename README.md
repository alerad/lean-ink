# Ink

**A visual language for mathematics in Lean 4.** Define a point once. Draw it, move it, and prove what stays true as it moves.

[Try it](README.md#try-it) · [Gallery](docs/gallery.md) · [API map](docs/api.md) · [Guides](docs/README.md) · [Release notes](CHANGELOG.md)

## Can you move P without changing the angle?

![P travels along a semicircle while two blue arms join it to the endpoints of the diameter](docs/assets/diameter.gif)

Pause anywhere between A and B. The triangle changes shape, but the angle at P stays at 90°. Watching a hundred frames might convince you. What about the instants **between** frames?

In [Diameter.lean](docs/examples/Diameter.lean), the same function, `tip`, supplies the point to the animation and to a theorem. Lean checks that the two arms have zero dot product at **every rational time**.

## Try it

Install [elan](https://github.com/leanprover/elan) and Git. While the repository is private, sign in to GitHub for HTTPS Git access. In a terminal (including PowerShell):

```sh
git clone https://github.com/alerad/lean-ink.git
cd lean-ink
lake exe cache get
lake build
```

Open the checkout in VS Code with the Lean 4 extension. Open [Diameter.lean](docs/examples/Diameter.lean) in the Lean editor and place the cursor on `#animate`. The infoview player needs no video encoder.

Ink targets Lean and Mathlib **v4.35.0**. [Add Ink to a Lake project](docs/getting-started.md#use-ink-in-an-existing-project).

## From a picture to a proof

Try changing the playback speed. The proof never mentions a frame rate.
[Follow the argument](docs/reasoning.md) or paste this into a fresh Lean file:

```lean
import Ink.Widget
open Ink

def A : Point ℚ := ⟨-1, 0⟩
def B : Point ℚ := ⟨1, 0⟩
def upper : CircularArc ℚ :=
  ⟨⟨⟨0, 0⟩, 1⟩, A, B, .clockwise⟩

def tip := Animation.followArc upper

def frameAt (p : Point ℚ) : Figure ℚ :=
  (draw upper).gray + (Ink.segment A B).gray +
  (Ink.segment A p).blue + (Ink.segment p B).blue + (draw p).red

#animate (Animation.map frameAt tip) with { playback := .pingPong }

theorem arms_perpendicular (t : Time) :
    ((tip t).x + 1) * ((tip t).x - 1) + (tip t).y ^ 2 = 0 := by
  have valid : upper.Valid := by
    norm_num [CircularArc.Valid, Circle.On, dist2, upper, A, B]
  have h : upper.circle.On (tip t) :=
    Animation.followArc_on_circle upper valid t
  simp only [Circle.On, dist2, upper, sub_zero] at h
  linear_combination h
```

At the endpoints one arm vanishes, so the equation still holds but there is no triangle. The separate `frame_geometry` theorem checks the segments we actually draw. Neither theorem certifies the pixels. [What does Lean check?](docs/semantics.md)

## Change the question

| What if I move the endpoint myself? | How do I explain a construction? |
| :--- | :--- |
| ![A point moves along an arc, tracing a quarter circle](docs/assets/compass-arc.gif) | ![Two compass circles reveal a perpendicular bisector](docs/assets/bisector.gif) |
| [Drag a point](docs/animation.md#loci-and-dragging) with `#drag`. Lean recomputes your checks at exact rational coordinates. Use `locus` to trace a dependent point along a motion. | [Write one plan](docs/animation.md#one-construction-several-explanations). Show the result, expand a named step, or focus on it with its prerequisites. Prove which outputs agree. |

[Invert a line into a circle or morph figures by reference](docs/animation.md#inversion-and-morphs). For other kinds of drawing, explore [Bézier curves, tiles and SVG paths](docs/gallery.md).

## Built with Ink: Compass

**One program, two walks.** Keep all fourteen ruler-and-compass instructions. Choose a different crossing. A side becomes a diagonal.

![Two runs of Compass: a pentagon on the left and a pentagram on the right](docs/assets/compass-twins.svg)

[Compass](https://github.com/alerad/lean-compass) proves that both runs satisfy the same program. Ink draws their exact objects through a screen projection. In the [linked viewer](https://github.com/alerad/lean-compass/blob/main/Examples/Explore.lean), select reference 9 in one panel to find the corresponding first step in the other.

[Read the mathematics](https://github.com/alerad/lean-compass/blob/main/docs/classics/Pentagon.md) · [How the preview was made](docs/gallery.md#beyond-the-gallery)

## Save and share

**Export requirements.** SVG and native PNG need only Lean. Animation raster
export defaults to `.librsvg` (install `rsvg-convert` for colour and labels).
Use `backend := .native` for grayscale with bundled labels. Both GIF and
MP4 also require FFmpeg (with libx264 for MP4).

| What would you like to do? | Start here |
| --- | --- |
| Get your first diagram on screen | [Draw, change, animate](docs/getting-started.md) |
| Build the example above from a mathematical question | [Reasoning with Ink](docs/reasoning.md) |
| Inspect a construction or export a movie | [Practical recipes](docs/recipes.md) |
| Compose paths, labels and interactive panels | [Pages](docs/pages.md) |
| Choose a representation or find a theorem | [API map](docs/api.md) |
| Understand exactly what a proof covers | [Geometry, time and rendering](docs/semantics.md) |

[Apache-2.0](LICENSE) · [Build and test](docs/development.md)
