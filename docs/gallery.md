# Seven drawings you can change

Run `lake build` at the repository root first. Open any source below and put the cursor on a display command. Change one definition, then check which proof still works. [Setup](../README.md#try-it) · [Regenerate previews](development.md)

## 1. Can a triangle change shape without changing its top angle?

![Three positions on the upper semicircle with right angles marked](assets/diameter.svg)

[Diameter.lean](examples/Diameter.lean) · [Walk through the proof](reasoning.md)

A single point drives both arms. Lean checks the dot product for every rational time, and separately checks the ordered geometry of the drawing. Switch from clockwise to counterclockwise. Which proof would notice that the point now travels below the diameter?

<details>
<summary>Show answer</summary>

Yes. Both endpoints stay on the diameter and the moving vertex stays on the circle. Neither proof detects the switch: the dot product is still zero, and `frame_geometry` uses whichever arc `upper` names. To distinguish the halves, check the sign of the tip’s y-coordinate at an interior time. At the endpoints the triangle degenerates.

</details>

## 2. Where do two circles meet?

![The perpendicular bisector emerges from two equal circles](assets/bisector.gif)

[Bisector.lean](examples/Bisector.lean) · [Inspect a dependency graph](examples/Explore.lean)

A captioned timeline holds the intersections longer than the opening segment. The proof characterizes **all** points equidistant from the two centers. Change the dwell times, then try moving just one center. For the stronger claim that these are the only two intersections, see [Figures](figures.md).

<details>
<summary>Show answer</summary>

The intersections are (0, 4) and (0, −4). Equal distances force x = 0, so either circle gives 9 + y² = 25. Changing the timing cannot affect this. Moving one center generally moves the perpendicular bisector, so the proof for x = 0 no longer applies.

</details>

## 3. How does a point follow a Bézier curve?

![Three levels of linear interpolation drawing a cubic](assets/casteljau.gif)

[Casteljau.lean](examples/Casteljau.lean)

The blue and purple lines show successive interpolations. The red point uses the cubic evaluator that defines membership in the curve. Move a control point and watch the intermediate lines change. The proof still supplies the same witness: the input time.

<details>
<summary>Show answer</summary>

Interpolate each pair of neighboring controls at the same time t. Three new points become two, then one. That last point is the cubic evaluator itself, so `onCurve` still works when you change the controls.

</details>

## 4. Can you undo a reflection?

![A cubic edge and the leaf formed by reflecting it](assets/leaf.svg)

[Leaf.lean](examples/Leaf.lean) · [Compare two histories](examples/Compare.lean)

A construction remembers how you made it. Undo the last overlay to recover the two sides. Convert the leaf to a figure and prove its real centerline is unchanged. Now compare one long stroke with two short ones: different histories can cover the same points.

<details>
<summary>Show answer</summary>

Yes. Reflecting twice restores the original edge. Here `undo` does something different: it splits the overlay into the original edge and its reflection. The comparison example shows why the covered points alone cannot recover that history.

</details>

## 5. What if the mirror falls between cells?

![A reflected tile on the integer lattice](assets/tile.png)

[Symmetry.lean](examples/Symmetry.lean)

The lattice stores twice the axis coordinate. Change 5 to 4 throughout the tile example to put the mirror on a column. Doubling twice still adds nothing. The second drawing uses a fixed-size pixel grid instead of an unbounded lattice.

<details>
<summary>Show answer</summary>

At x = 5/2, columns 2 and 3 swap. At x = 2, column 2 maps to itself, so the two halves share a column. In either case the first doubling already includes every reflected cell.

</details>

## 6. Is this SVG path symmetric?

![A symmetric house with a diamond attic window](assets/home.png)

[SvgProof.lean](examples/SvgProof.lean)

A path literal becomes a construction. First check that conversion succeeded, then prove the outline correspondence and test reflection about the middle of the canvas. Move one corner. An asymmetric path can still convert perfectly.

<details>
<summary>Show answer</summary>

Yes. Reflection sends x to 24 − x, exchanging the roof corners and fixing the peak. The doorway and attic window also match. Move just the left eave and the symmetry check fails even though conversion still succeeds.

</details>

## 7. Does slowing down change where you go?

![A red point eases smoothly along the diagonal from (0, 0) to (1, 1)](assets/track.gif)

[Time.lean](examples/Time.lean) · [Time and support](semantics.md)

Scrub a point moving along a diagonal with a smooth start and finish. Lean checks that the rational motion stays inside the real sweep. The real clock reaches every intermediate time; the rational clock need not. Try replacing the subset claim with equality: which coordinates could never appear in a rational frame?

<details>
<summary>Show answer</summary>

Over real time, smoothstep still reaches the entire diagonal. A rational frame cannot reach (√2/2, √2/2): its coordinates are irrational. That is why the example proves inclusion rather than equality.

</details>

## Beyond the gallery

![A pentagon and its conjugate star](assets/compass-twins.svg)

[Compass](https://github.com/alerad/lean-compass) uses Ink to compare two executions of a single construction. Open `Examples/Explore.lean` in Compass and put the cursor on `#explore twinPanels`. Compare references 6 (golden cut), 9 (first step) and 17 (return). Which objects coincide again?

<details>
<summary>Show answer</summary>

Reference 17 returns to B in both runs. The golden cuts and first steps differ: the shared references identify corresponding construction steps, not equal coordinates.

</details>

The preview is an unchanged copy of [twins.svg](https://github.com/alerad/lean-compass/blob/219b9acc38d7cd78cbcaa2232a119604fbc6048d/docs/ink/twins.svg), generated by [Explore.lean](https://github.com/alerad/lean-compass/blob/219b9acc38d7cd78cbcaa2232a119604fbc6048d/Examples/Explore.lean). See the [render inputs](https://github.com/alerad/lean-compass/blob/219b9acc38d7cd78cbcaa2232a119604fbc6048d/docs/ink/provenance.json). Ink itself does not depend on Compass.

[Docs index](README.md)
