import Ink.Page
import Ink.Core
import Ink.Graphics
import Ink.Geometry
import Ink.Construction
import Ink.Discrete
import Ink.Figure
import Ink.Bridge
import Ink.Motion
import Ink.Animation
import Ink.Render
import Ink.Widget

/-!
# Ink: drawing in Lean

Ink represents drawings as exact data and renders them.

**Five kinds of drawing.**
* A **mathematical figure** (`Figure K R`) stores exact geometry over `K`, styling and
  references into `R`. Inspect its scene with `#explore`; see `Tests/Quickstart.lean`.
* A **construction** (`Term`) is built from rational segments and cubic Béziers by naming parts,
  moving them, overlaying and mirror-copying. It is data, so its history can be inspected and
  undone (`Term.undo`), and it flattens to finitely many exact primitives (`Term.prims`). Its
  meaning is the set of points it draws (`Term.support`). Decidable checks compare two
  constructions (`Term.coveredBy`) or keep one in the canvas (`Term.inCanvas`). `polyline` is
  a pen stroke through a list of points.
* A **pixel image** (`Px n`) is an `n × n` grid of booleans, drawn by rows (`ofRows`) and shown
  as text by `#eval`. Every claim about a small image is checked by `decide`.
* **Lattice ink** (`LatticeInk`) is a finite set of cells of `ℤ²`, freely positioned and written
  as pictures (`Lattice.parse ["#..", "###"]`). It can be mirrored, turned, copy-mirrored and
  split across any axis (`Ink.Discrete.Lattice`).
* An **icon** (`Icon`) is SVG geometry held exactly: contours of lines, quadratic and cubic
  Béziers and elliptical arcs (stored as written, so a circle is exact), under transforms, each
  shape with a fill (nonzero or even-odd) and a stroke (width, caps, joins, dashes). Stroke and
  fill icon sets are read from SVG by a standalone reader that names whatever it does not model
  (`Icon.readSvg`), serialized with an explicit number policy, and rendered (`Ink.Graphics`). Its meaning is the points on
  its contours (`Icon.outline`); one without arcs or rotations is a construction drawing exactly
  that outline (`Icon.support_toTerm`).

**Shapes and compositions.** `Ink.Construction.Shapes` provides straight strokes and cubic
approximations to elliptical quadrants, ellipses and circles. Place a unit drawing into
a rectangle with `Term.intoBox`. Drawings compose by copying across any pivot line (`mirrorCopyX`,
`mirrorCopyY`), turning, cutting along a line (`cutLeft`, `cutAbove`, …) and straightening curves
(`Ink.Construction.Compose`). `Term.drawsSame` certifies some equalities of point sets, splitting
segments where collinear pieces meet, so such equalities are proved by `decide`. Operations are
data (`Ink.Construction.Op`), so a derivation `derives src ops dst fit` is checked by `decide`, comparing the
drawings exactly, up to translation, or up to translation and scaling of each axis.

**Moving drawings.** The eight symmetries of the square (`DihedralGroup 4`, from a quarter turn
and a mirror) act on the canvas `[0, 1]²` about its centre, on pixel positions and on images.
On rational points they are computable (`qact`) and agree with the real ones (`toR_qact`), so
moving a construction moves exactly what it draws (`Prim.support_act`). Copy-mirroring (`double`)
overlays a part with its mirror image; images and lattice ink copy-mirror this way.

**Rendering** (`Ink.Render`). Every drawing is `Drawable`:
* `#draw t` shows it in the infoview; `#draw (s := {size := 128, pen := 1/16}) t` with a style.
* `#eval Ink.writeSvg "out/t.svg" t` writes SVG. Constructions are written exactly: lengths
  and coordinates are rescaled to terminating decimals.
* `#eval Ink.writePng "out/t.png" t` writes PNG with a pure-Lean encoder: constructions are
  stroked with an anti-aliased round pen; pixels and lattice cells are solid blocks.
* Icons are filled and stroked as their SVG says (`currentColor` is the style's ink); their
  stroke widths are their own.
* `Sheet` lays out labelled drawings in a grid.
* `Layers` draws several constructions in one view, each with its own pen and ink colour.
* `Style` sets the pixel size, the pen width (a fraction of the canvas), and the ink and paper
  colours.
-/
