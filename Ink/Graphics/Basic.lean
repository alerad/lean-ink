/-!
# Icons: exact paths, fills and strokes

Story: `Ink.Graphics`.

An icon is a list of painted shapes in the coordinates of its view box (SVG user units, `y`
down). Every number is rational and nothing lossy is stored: an imported SVG keeps each segment,
arc and transform as written (relative commands made absolute, `H`/`V` written as lines,
reflected `S`/`T` control points made explicit). Rendering, flattening and shading are derived
views (`Ink.Graphics.Raster`); the meaning of a path is the set of points it draws
(`Ink.Bridge.IconMeaning`).

* `Seg`, `Seg.to`: one drawing command from the current point: a line, a quadratic or cubic
  Bézier, or an elliptical arc in SVG's endpoint form (radii, rotation in degrees, large-arc and
  sweep flags, end point). The arc is stored as written because its centre is often irrational:
  rounded endpoints rarely lie at exactly rational distance from a rational centre.
* `Contour`, `Contour.ends`: a start point, segments in pen order, and whether it is closed.
* `Xform`: an SVG transform: an exact affine matrix, or a rotation or skew by rational degrees.
* `Color`, `Paint`, `FillRule`, `Cap`, `Join`, `Stroke`, `Shape`: what a shape draws and how.
* `Icon`, `Icon.ofShapes`: a view box and shapes in paint order.
-/

namespace Ink

/-- A point with rational coordinates. -/
abbrev Pt := Rat × Rat

/-- One drawing command, starting from the current point. -/
inductive Seg
  /-- A straight line to `to`. -/
  | line (to : Pt)
  /-- A quadratic Bézier with control point `c`. -/
  | quad (c to : Pt)
  /-- A cubic Bézier with control points `c₁ c₂`. -/
  | cubic (c₁ c₂ to : Pt)
  /-- An elliptical arc to `to` (SVG endpoint form): radii `rx ry`, the ellipse's `x` axis
  turned by `rot` degrees, the larger or smaller of the two candidate arcs, and the positive
  (`sweep`) or negative angular direction. -/
  | arc (rx ry rot : Rat) (large sweep : Bool) (to : Pt)
  deriving DecidableEq, Repr, Inhabited

/-- The end point of a segment. -/
def Seg.to : Seg → Pt
  | .line p | .quad _ p | .cubic _ _ p | .arc _ _ _ _ _ p => p

/-- A connected pen stroke: a start point, segments in pen order, and whether it is closed back
to the start (SVG `Z`). -/
structure Contour where
  start : Pt
  segs : List Seg
  closed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The current point after each segment, starting with the start point. -/
def Contour.ends (c : Contour) : List Pt := c.start :: c.segs.map Seg.to

/-- The last point drawn, before closing. -/
def Contour.last (c : Contour) : Pt := (c.segs.getLast?.map Seg.to).getD c.start

/-- An SVG transform. Translation and scaling are written as matrices. -/
inductive Xform
  /-- `(x, y) ↦ (a x + c y + e, b x + d y + f)`: SVG's `matrix(a b c d e f)`. -/
  | matrix (a b c d e f : Rat)
  /-- A rotation by `deg` degrees about `(cx, cy)`, positive from `x` towards `y`. -/
  | rotate (deg cx cy : Rat)
  /-- `x ↦ x + tan(deg) y`. -/
  | skewX (deg : Rat)
  /-- `y ↦ y + tan(deg) x`. -/
  | skewY (deg : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- A colour: the context colour (`currentColor`, the style's ink) or an RGB triple. -/
inductive Color
  | current
  | rgb (r g b : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A colour with an opacity in `[0, 1]`. -/
structure Paint where
  color : Color := .current
  opacity : Rat := 1
  deriving DecidableEq, Repr, Inhabited

/-- Which points a fill covers: nonzero winding number, or odd winding number. -/
inductive FillRule
  | nonzero
  | evenodd
  deriving DecidableEq, Repr, Inhabited

/-- How an open stroke ends. -/
inductive Cap
  | butt
  | round
  | square
  deriving DecidableEq, Repr, Inhabited

/-- How a stroke turns a corner between segments. -/
inductive Join
  | miter
  | round
  | bevel
  deriving DecidableEq, Repr, Inhabited

/-- A stroke: paint, width in user units, caps, joins, the miter limit, and dashes (lengths
alternating on and off, starting `dashOffset` into the pattern; empty for a solid line). -/
structure Stroke where
  paint : Paint := {}
  width : Rat := 1
  cap : Cap := .butt
  join : Join := .miter
  miterLimit : Rat := 4
  dashes : List Rat := []
  dashOffset : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A painted path: contours, the transforms applied to them (outermost first), a fill and a
stroke (painted in that order), and the element it came from. -/
structure Shape where
  contours : List Contour
  xf : List Xform := []
  fill : Option Paint := some {}
  fillRule : FillRule := .nonzero
  stroke : Option Stroke := none
  source : String := "path"
  deriving DecidableEq, Repr, Inhabited

/-- An icon: the view box `(x, y, width, height)` in user units and shapes in paint order. -/
structure Icon where
  viewBox : Rat × Rat × Rat × Rat
  shapes : List Shape
  deriving DecidableEq, Repr, Inhabited

/-- An icon of the given shapes on a square view box of the given side. -/
def Icon.ofShapes (side : Rat) (shapes : List Shape) : Icon := ⟨(0, 0, side, side), shapes⟩

/-- Reflect in user coordinates, outside each existing transform. -/
def Icon.reflectVertical (i : Icon) (x : Rat := 0) : Icon :=
  let (a,b,w,h) := i.viewBox
  {viewBox := (2*x-a-w,b,w,h), shapes := i.shapes.map fun s => {s with xf := .matrix (-1) 0 0 1 (2*x) 0 :: s.xf}}
def Icon.reflectHorizontal (i : Icon) (y : Rat := 0) : Icon :=
  let (a,b,w,h) := i.viewBox
  {viewBox := (a,2*y-b-h,w,h), shapes := i.shapes.map fun s => {s with xf := .matrix 1 0 0 (-1) 0 (2*y) :: s.xf}}

end Ink
