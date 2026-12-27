# Seven drawings you can change

Open any source below and put the cursor on a display command. Change one definition, then check which proof still works. [Setup](../README.md#try-it) · [Regenerate previews](development.md)

## 1. Can a triangle change shape without changing its top angle?

![Three positions on the upper semicircle with right angles marked](assets/diameter.svg)

[Diameter.lean](examples/Diameter.lean) · [Walk through the proof](reasoning.md)

A single point drives both arms. Lean checks the dot product for every rational time, and separately checks the ordered geometry of the drawing. Switch from clockwise to counterclockwise. Which proof would notice that the point now travels below the diameter?

## 2. Where do two circles meet?

![The perpendicular bisector emerges from two equal circles](assets/bisector.gif)

[Bisector.lean](examples/Bisector.lean) · [Inspect a dependency graph](examples/Explore.lean)

A captioned timeline holds the intersections longer than the opening segment. The proof characterizes **all** points equidistant from the two centers. Change the dwell times, then try moving just one center. For the stronger claim that these are the only two intersections, see [Figures](figures.md).

## 3. How does a point follow a Bézier curve?

![Three levels of linear interpolation drawing a cubic](assets/casteljau.gif)

[Casteljau.lean](examples/Casteljau.lean)

The blue and purple lines show successive interpolations. The red point uses the cubic evaluator that defines membership in the curve. Move a control point and watch the intermediate lines change. The proof still supplies the same witness: the input time.

## 4. Can you undo a reflection?

![A cubic edge and the leaf formed by reflecting it](assets/leaf.svg)

[Leaf.lean](examples/Leaf.lean) · [Compare two histories](examples/Compare.lean)

A construction remembers how you made it. Undo the last overlay to recover the two sides. Convert the leaf to a figure and prove its real centerline is unchanged. Now compare one long stroke with two short ones: different histories can cover the same points.

## 5. What if the mirror falls between cells?

![A reflected tile on the integer lattice](assets/tile.png)

[Symmetry.lean](examples/Symmetry.lean)

The lattice stores twice the axis coordinate. Change 5 to 4 throughout the tile example to put the mirror on a column. Doubling twice still adds nothing. The second drawing uses a fixed-size pixel grid instead of an unbounded lattice.

## 6. Is this SVG path symmetric?

![An outlined house](assets/home.png)

[SvgProof.lean](examples/SvgProof.lean)

A path literal becomes a construction. First check that conversion succeeded, then prove the outline correspondence and test reflection about the middle of the canvas. Move one corner. An asymmetric path can still convert perfectly.

## 7. Does slowing down change where you go?

![A red point eases smoothly along the diagonal from (0, 0) to (1, 1)](assets/track.gif)

[Time.lean](examples/Time.lean) · [Time and support](semantics.md)

Scrub a point moving along a diagonal with a smooth start and finish. Lean checks that the rational motion stays inside the real sweep. The real clock reaches every intermediate time; the rational clock need not. Try replacing the subset claim with equality: which coordinates could never appear in a rational frame?

[Docs index](README.md)
