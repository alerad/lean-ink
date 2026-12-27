# API map

Choose the object you want to reason about. Import its module directly when working without the editor widgets.

| Goal | Import | Useful names |
| --- | --- | --- |
| State incidence equations | `Ink.Geometry.Plane` | `Point K`, `Line.through`, `Circle.through`, `Circle.compass`, `dist2`, `Col` |
| Select a directed arc | `Ink.Geometry.Arc` | `CircularArc.Valid`, `.On`, `.reverse`, `.complement` |
| Compose a diagram | `Ink.Figure` | `Figure K R`, `draw`, `Ink.segment`, `polygon`, `Figure.bezier`, `.support` |
| Attach identities | `Ink.Figure` | `.ref`, `.refs`, `.only`, `.highlight`, `.scene`, `.dependsOn` |
| Animate data | `Ink.Motion` | `tween`, `Animation.map`, `.zipWith`, `.retime`, `.Always` |
| Animate drawings | `Ink.Animation` | `Animation.grow`, `.drawCubic`, `.followArc`, `.sweepCircle`, `Storyboard.drawOver` |
| Vary explanation depth | `Ink.Animation.Plan` | `Plan.resolve`, `Scope.expand`, `Scope.focusOn`, `Plan.compile`, `Plan.Coherent`, `CertifiedPlan` |
| [Trace a dependent point](animation.md#loci-and-dragging) | `Ink.Animation` | `locus`, `locus_on`, `Animation.trace` |
| [Drag a point](animation.md#loci-and-dragging) | `Ink.Widget` | `Draggable`, `Draggable.update`, `#drag` |
| [Invert a figure](animation.md#inversion-and-morphs) | `Ink.Figure` | `Circle.invertPoint`, `.invertLine`, `.invertCircle`, `GeneralizedCircle`, `Figure.invert` |
| [Match shared references](animation.md#inversion-and-morphs) | `Ink.Animation` | `morph`, `morph_start`, `morph_finish` |
| Inspect values | `Ink.Widget` | `#draw`, `#explore`, `#animate` |
| Compare construction histories | `Ink.Construction` | `Ink.Term`, `.prims`, `.undo`, `.drawsSame`, `derives` |
| Read SVG path data | `Ink.Graphics` | `Icon.parseSvg`, `Icon.readSvg`, `svg%`, `svg_file%`, `path%` |
| Relate paths to mathematical sets | `Ink.Bridge` | `Icon.outline`, `Icon.toTerm?`, `Term.toFigure`, `Term.realSupport_toFigure` |
| Work with finite cells | `Ink.Discrete` | `Px n`, `cells`, `Lattice.parse`, `Lattice.doubleV`, `Lattice.splitL` |

## Three distinctions that save time

- **A circle or a cubic approximation?** Use `draw (Circle.through o p)` for incidence. `Ink.circle` builds an `Ink.Term` using four cubic approximations.
- **Change coordinates or move a figure?** Use `.mapScalars` to apply a function to stored scalars, including line coefficients and squared radii. Use `.translate`, `.quarterTurn` or `.reflectVertical` for spatial motion.
- **Move a point or reveal a stroke?** `followArc` returns a moving point. `sweepArc` returns a growing figure. `trace` joins sampled positions with chords that can leave the circle.

## Extending Ink

For a domain object with a geometric interpretation, implement `ToFigure K α`. A `Projection K` supplies approximate rational display coordinates. To retain identities, return a `Figure K R` directly with your own reference type R. For a custom graphic with its own SVG and bitmap renderers, implement `Drawable α`.

[Docs index](README.md)

## Import boundaries and migration

**API changes.** After `open Ink`, use `Ink.segment`, `Ink.line`, `Ink.dot`,
`Ink.double` and `Ink.render` explicitly. The square-action lemma is now
`Ink.smul_add_vector`; raster helpers live under `Ink.Raster`. Import specific
Mathlib modules for unrelated results; Ink no longer imports all of Mathlib.

Use `import Ink` for the full API, including `#draw`, `#explore` and `#animate`.
For narrower imports, choose the smallest entry point you need:

| Import | Contents |
|---|---|
| `Ink.Core` | Affine maps, bounds, cubic subdivision, decimals and XML |
| `Ink.Graphics.Svg` | Vector data, parser, literals and serializer, no rasterizer |
| `Ink.Graphics` | Replaces `Ink.Icon`; adds native rasterization and file output, no Mathlib |
| `Ink.Geometry`, `Ink.Construction`, `Ink.Discrete` | Geometry, construction history and discrete drawings, without renderers |
| `Ink.Figure.Meaning` | Mathematical support, incidence and transformations |
| `Ink.Figure`, `Ink.Render` | Scenes and cameras; rendering adapters including constructions and discrete drawings |
| `Ink.Bridge` | Explicit conversions and their proofs |
| `Ink.Motion` | Time, easing, interpolation, timelines, sampling and invariants |
| `Ink.Animation` | Animated drawings, storyboards and file export without Ink widgets |
| `Ink.Widget` | Interactive commands |

Pre-launch changes: replace `QAff` with `Affine2 ℚ` (row-major; use
`Affine2.ofSvgMatrix` for SVG order). Use `reflectVertical` for a fixed x
and `reflectHorizontal` for a fixed y. Figure scalar maps are now
`mapScalars`; `mapMarks` changes whole marks. `Camera.compile` returns a
`CompiledScene`; use `compiled.items` for the mark list and
`compiled.svg style ids` instead of `Camera.svg style items ids`. `Layer.ink` now takes a
`Paint`, not CSS text. Layers use ordinary paint order and opacity instead
of minimum grayscale, and thin construction strokes no longer have a
minimum pixel radius.

`Term.toFigure` preserves the real centerline: `Figure.realSupport` casts
controls **before** taking support. Ordinary rational support only contains
rational points. `Term.toIcon` flips y for SVG; the outline theorem excludes
stroke width, labels, clipping and rasterization. Neither conversion is implicit.

For well-formed icons, `toSvgExact` rejects nonterminating numeric fields
that cannot be rescaled, such as opacity 1/3. `toSvgText` rounds those to
12 decimal places. Both can rescale lengths and the view box together:
re-import need not give identical data. For compact previews use
`icon.exportSvg (.rounded 6)` to round all numbers without rescaling.

Scene SVG rounds at four decimal places in screen space, avoiding huge
common denominators. Native grayscale uses SVG import colors for ink and
paper (no paper means white). `Camera.compile_paths` relates each compiled
scene to the successfully projected contours in drawing order;
`Frame.screen_lerp` and `Frame.screen_cubic` cover exact evaluation before
rounding. This does not verify clipped or rasterized pixels.
`Figure.support_translate`, `support_scale` (unit factor), `support_quarterTurn`
and both reflection laws describe the corresponding point-set images.

Use `reflectVertical` and `reflectHorizontal` across drawing types.
Figures reflect at the origin, pixels about the grid center, and terms
and icons accept an axis coordinate (icons also reflect the viewport).
Lattice ink uses twice the coordinate, allowing half-cell axes.
