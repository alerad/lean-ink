# lean-ink

[Quickstart](QUICKSTART.md) · [Executable examples](Tests/Quickstart.lean)

**Drawing in Lean 4, where a picture is data you can prove things about.**

Ink draws exact constructions, pixel images and lattice ink, moves them by the symmetries of the
square, and renders them to SVG, PNG and the infoview. The PNG encoder is written in Lean; SVG
output of a construction is exact up to a common coordinate rescaling.

**Export requirements.** SVG and native PNG need only Lean. Animation raster
export defaults to `.librsvg` (install `rsvg-convert` for colour and labels).
Use `backend := .native` for grayscale without figure labels. Both GIF and
MP4 also require FFmpeg (with libx264 for MP4).

**API changes.** After `open Ink`, use `Ink.segment`, `Ink.line`, `Ink.dot`,
`Ink.double` and `Ink.render` explicitly. The square-action lemma is now
`Ink.smul_add_vector`; raster helpers live under `Ink.Raster`. Import specific
Mathlib modules for unrelated results; Ink no longer imports all of Mathlib.

## A moving picture with a theorem

![De Casteljau construction of a cubic Bézier curve](docs/casteljau.gif)

The red point lies on the cubic at **every rational time** in the unit interval.
[See the proof and five playable examples](Tests/Animation.lean) or
[make your own animation](ANIMATION.md). Use `import Ink` for the player,
`import Ink.Animation` for headless export or `import Ink.Motion` for generic motion.

## A picture with a theorem

A circle through a point contains that point by construction. Lean can also
check its squared radius without computing a square root.

```lean
import Ink
open Ink

def A : Point ℚ := ⟨-3, 0⟩
def P : Point ℚ := ⟨0, 4⟩
def C := Circle.through A P

#draw ((draw C).blue + (point P).red.label "P")
example : C.On P := Circle.on_through A P
example : C.r2 = 25 := by decide +kernel
```

## Quick start

```lean
import Ink
open Ink DihedralGroup

def edge : Term := .cubic ⟨(1/2, 1/8), (1, 3/8), (3/4, 5/8), (1/2, 7/8)⟩
def leaf : Term := .mirrorCopy (sr 0) edge

#draw leaf
#eval writeSvg "out/leaf.svg" leaf
#eval writePng "out/leaf.png" leaf {size := 512}
#eval writePng "out/grid.png" (Lattice.parse [".#.", "#.#", ".#."])
#eval writeSvg "out/sheet.svg" ({items := [("Edge", edge), ("Leaf", leaf)]} : Sheet Term)
```

Relative paths are relative to the working directory (the project root in the editor).

## What is in it

| Kind | Type | What it is |
| --- | --- | --- |
| Figure | `Figure K R` | Styled geometry over a scalar type, with references for inspection. |
| Construction | `Term` | Rational segments and cubic Béziers, built by naming, moving, overlaying and mirror-copying. Its history is data (`Term.undo`), its meaning is the set of points it draws (`Term.support`). |
| Pixel image | `Px n` | An `n × n` grid of booleans. Claims about small images are checked by `decide`. |
| Lattice ink | `LatticeInk` | A finite set of cells of `ℤ²`, written as pictures, mirrored, turned and split. |
| Icon | `Icon` | SVG geometry held exactly: lines, Béziers and elliptical arcs with fills and strokes. |

- **Comparing drawings.** `Term.drawsSame` is sound, not complete: `true` proves equal
  point sets; `false` does not prove inequality.
- **Layers.** `Layers` draws several constructions in one view, each with its own pen and ink
  colour.
- **Sheets.** `Sheet` lays out labelled drawings in a grid.
- [Bridge theorems and axiom checks](Tests/Viewport.lean)

The library overview is in [`Ink.lean`](Ink.lean).

## Icons

Stroke and fill icon sets (Lucide, Tabler, Material, Font Awesome, Bootstrap, …) are read by a
standalone SVG reader that names whatever it does not model, serialized, and rendered
with their fills and strokes. Inline styles override presentation attributes;
the last declaration wins. Cyclic `use` references are skipped. Expansion
stops at 100,000 element visits or nesting beyond depth 64; inspect
`Icon.parseSvg` notes for skipped content.

```lean
def house : IO Imported := Icon.readSvg "lucide/icons/house.svg"   -- with notes
def home : Icon := Icon.ofShapes 24 [{ contours := path% "M10 20v-6h4v6h5v-8h3L12 3 2 12h3v8z" }]
def bell : Icon := svg_file% "material/filled/notifications.svg"  -- literal data, for `decide`

#draw home
#eval writePng "out/home.png" home {size := 96}
-- Without arcs or rotations an icon is a construction drawing exactly its outline:
example : (home.toTerm?.getD .empty).drawsSame
    (.map (Affine2.reflectVertical (1 / 2)) (home.toTerm?.getD .empty)) = true := by decide +kernel
```

## Building

Ink is a standard Lake project on Lean `v4.35.0`. It depends on Mathlib.

```bash
lake exe cache get                 # fetch prebuilt Mathlib
lake build                         # build Ink
lake env lean Tests/Quickstart.lean # check examples and proofs
```

## Licence

Apache-2.0. See [LICENSE](LICENSE).

## Imports and migration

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

For the pixel regressions, run `lake env lean --run Tests/Exports.lean out/check`
then `python3 Tests/Exports.py out/check` (Pillow, librsvg, FFmpeg).

Check dependencies with `python3 Tests/Imports.py`. After `lake build Ink`,
run the Lean fixtures with `lake env lean Tests/Viewport.lean` and likewise
for the other files in `Tests/`. See [animation export](ANIMATION.md) for
the optional encoders.
