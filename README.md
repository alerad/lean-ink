# Ink

Define a mathematical object once in Lean 4. Compute with it, draw it in the infoview and prove things about it.

[Get started](docs/getting-started.md) · [Example gallery](docs/gallery.md) · [API map](docs/api.md) · [All guides](docs/README.md)

## A moving triangle, a fixed angle

![A red point travels along a semicircle while two blue segments join it to the diameter endpoints.](docs/assets/diameter.gif)

**Can you move P without changing the angle?** Start with the diameter from A to B. Slide P along the upper semicircle. Lean can check that the two arms have zero dot product at every rational time, even between the frames you see.

The [animation above](docs/examples/Diameter.lean) comes from this code. Both segments use the very same point as the theorem.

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

At either endpoint one arm has length zero. The equation still holds there. The right-angle interpretation applies to the interior triangle.

## Try it

With Lean’s toolchain manager (elan) and Git installed:

```sh
git clone https://github.com/alerad/lean-ink.git
cd lean-ink
lake exe cache get
lake build
```

Open the checkout in VS Code with the Lean 4 extension. Open [Diameter.lean](docs/examples/Diameter.lean) in the Lean editor and place the cursor on `#animate`. The infoview player needs no video encoder.

Ink targets Lean and Mathlib **v4.35.0**. [Add Ink to a Lake project](docs/getting-started.md#use-ink-in-an-existing-project).

**Export requirements.** SVG and native PNG need only Lean. Animation raster
export defaults to `.librsvg` (install `rsvg-convert` for colour and labels).
Use `backend := .native` for grayscale without figure labels. Both GIF and
MP4 also require FFmpeg (with libx264 for MP4).

| What would you like to do? | Start here |
| --- | --- |
| Get your first diagram on screen | [Draw, change, animate](docs/getting-started.md) |
| Build the example above from a mathematical question | [Reasoning with Ink](docs/reasoning.md) |
| Inspect a construction or export a movie | [Practical recipes](docs/recipes.md) |
| Choose a representation or find a theorem | [API map](docs/api.md) |
| Understand exactly what a proof covers | [Geometry, time and rendering](docs/semantics.md) |

## What does Lean check?

The theorem above concerns the point that drives the animation. Lean checks its coordinates using exact arithmetic. Ink projects geometry for display, rounds SVG coordinates and samples frames. The accompanying `frame_geometry` theorem checks which segments the figure contains. Neither proof certifies pixels.

Explore [seven worked examples](docs/gallery.md), from a Bézier construction to a symmetry proof about an SVG path.

[Apache-2.0](LICENSE) · [Build and test](docs/development.md)
