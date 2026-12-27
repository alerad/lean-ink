# Geometry, time and rendering

## What does “the same drawing” mean?

Reversing a segment swaps its endpoints. Its set of points stays the same. Coloring it red changes the marks while preserving geometry. Drawing it twice can change the rendered opacity even though set union removes duplicates.

| Claim | What to compare |
| --- | --- |
| Same history | Equality of `Ink.Term` values |
| Same ordered marks including style | Equality of `Figure` values |
| Same ordered geometry | `.geometry` |
| Same centerline point set over K | `.support` on `Figure K R` |
| Same real centerlines from rational controls | `.realSupport` on `Figure ℚ R` |
| Same final pixels | Compare rendered bitmaps for a specified backend and style |

A rational segment from (0, 0) to (1, 0) has no point with x = √2/2 in its rational support. Its real support contains that point. Ink first casts the defining data to the reals and then evaluates the geometry.

## What does “throughout” mean?

A motion assigns a value to a time. It need not be continuous. A property `a.Always P` holds for every input time. A sweep takes the union of the sets represented by those values.

- **Retiming** preserves every pointwise invariant by substitution.
- **Surjective retiming** also preserves the swept set. This condition is sufficient. A constant drawing needs no such condition.
- **Rational time** makes squaring miss ½. A point moving as (t, 0) loses the midpoint under this clock. A growing segment can still cover the whole segment because its final frame includes every earlier point.
- **Real time** admits the intermediate value argument in `RealAnimation.swept_retime`. A continuous clock fixing 0 and 1 reaches every time in between.
- **Sampling** chooses finitely many instants. `schedule_spec` checks durations before encoding. It gives no bound on the visual error between samples.

## Where do the guarantees end?

For [the diameter example](reasoning.md), the proof concerns the coordinates of P. Change a blue line to end at an unrelated point and the theorem about P will still pass. Try it in [Diameter.lean](examples/Diameter.lean): the separate `frame_geometry` proof will fail because it checks the ordered geometry of the actual figure. Changing only the color leaves both proofs intact.

`Camera.Frame.screen_cubic` proves an exact identity before rounding. `Camera.compile_paths` accounts for the paths returned by the contour compiler. The compiler can clip or omit marks and approximate radii. For example, a valid arc with equal endpoints has singleton support, while the display compiler omits that arc. Add an explicit point if the endpoint must be visible.

For SVG input, review `Imported.notes`. The literal elaborators turn parser output into Lean data. The kernel checks claims about those data. `Icon.support_toTerm` concerns outlines after successful conversion, excluding paint, stroke thickness and any features skipped during import.

[Docs index](README.md)
