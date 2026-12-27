# Draw, change, animate

You’ll draw a semicircle, put a point on it and see why halfway through an animation can look different from halfway along a curve.

## 1. Get a picture

Follow the [checkout instructions](../README.md#try-it) first. From the directory containing the Lake configuration, run `lake build`. Open that directory in an editor with the Lean extension. Create a fresh Lean file there or follow along in [First.lean](examples/First.lean).

After `open Ink`, you can write `draw` directly. Use `Ink.segment` to distinguish the drawing command from Mathlib’s `segment`.

Keep the following blocks together in one file. Put the cursor on each display command to see its output in the infoview.

```lean
import Ink.Widget
open Ink

def A : Point ℚ := ⟨-1, 0⟩
def B : Point ℚ := ⟨1, 0⟩

#draw ((Ink.segment A B).blue + (draw A).red + draw B)
```

![A blue horizontal segment with a red point on the left and a black point on the right](assets/first-step1.svg)

You should see a horizontal segment with a red point on the left. The type `Point ℚ` gives both coordinates exact rational values. The `+` operator stacks drawings in order. The points appear on top because they come last.

## 2. Choose a side

```lean
def upper : CircularArc ℚ :=
  ⟨⟨⟨0, 0⟩, 1⟩, A, B, .clockwise⟩

#draw (draw upper + (Ink.segment A B).dashed)
```

![An upper semicircular arc over a dashed horizontal diameter](assets/first-step2.svg)

Read the nested brackets from the inside out. The center is `⟨0, 0⟩`. The next field holds the **squared radius**. The arc adds its start, finish and direction.

Traveling clockwise from the left endpoint takes you over the top. Predict what happens if you swap A and B. Try it, then restore the definition.

## 3. Freeze time

```lean
def tip := Animation.followArc upper

def viewAt (p : Point ℚ) :=
  (draw upper).gray + (Ink.segment A p).blue + (draw p).red

#draw (viewAt (tip (Time.clamp (1/2))))
#eval tip (Time.clamp (1/2))
```

![A red point at (3/5, 4/5) on the upper semicircle, past the top, joined to the left endpoint by a blue segment](assets/first-step3.svg)

Look at the point before reading the coordinates. Did you expect it at the top?

At time ½ the point is **(3/5, 4/5)**. The construction interpolates a direction between a tangent and a chord. The direction determines the next intersection with the circle. Equal time steps can cover different angles.

**Try it.** Find the time when the point reaches (0, 1). Hint: the diameter has twice the length of the initial tangent vector.

<details>
<summary>Check your answer</summary>

Use `Time.clamp (1/3)`. The horizontal and vertical components of the direction are then equal. From A the line of slope 1 meets the circle again at (0, 1).

</details>

## 4. Play the same drawing

```lean
def movie := Animation.map viewAt tip

#animate movie with { playback := .pingPong }
```

![A red point traveling back and forth along the gray upper semicircle with a blue chord from the left endpoint](assets/first-movie.gif)

The player moves the point out and back. Scrub to a frame. The gray guide stays fixed while the blue segment changes.

You already wrote all of the drawing code in step 3. An animation is a function of time. `Animation.map` applies your drawing function to each value it returns.

## If you get stuck

- **Unknown module** — Check that the editor opened the project root and the build completed.
- **The file checks but there’s no player** — Open the Lean infoview and place the cursor on the command. Terminal elaboration alone won’t display a widget.
- **The point seems stationary** — Keep the guide in the frame or set a fixed camera. A camera fitted to a single point can follow it.

Next, [add a second arm and prove an invariant](reasoning.md). You can also [export this movie](recipes.md).

## Use Ink in an existing project

Match both versions before adding Ink: your `lean-toolchain` must specify `leanprover/lean4:v4.35.0`, and any direct Mathlib dependency must use `v4.35.0`. Add this to `lakefile.toml`:

```toml
[[require]]
name = "ink"
git = "https://github.com/alerad/lean-ink.git"
rev = "v0.1.0"
```

Run `lake update ink`, `lake exe cache get`, then `lake build Ink`. Commit the resulting `lake-manifest.json`. Paste step 1 into a new Lean file. Use `import Ink` for the complete API, including [Page](pages.md) and [Plan](plans.md). Compass is optional.

[Docs index](README.md)
