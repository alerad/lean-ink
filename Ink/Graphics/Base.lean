import Ink.Core.Viewport
import Ink.Core.Xml
/-!
# Rendering foundations, without Mathlib

Story: `Ink`.

What every renderer shares, kept free of Mathlib so that programs that only parse and render
(`Ink.Graphics`, the icon checker) compile quickly.

* `Xml`, `Xml.render`, `Xml.attr`, `Svg.document`, `Svg.square`: SVG elements and
  their text.
* `View`, `Style`, `Style.background`, `svgFrame`: output size in pixels, pen width in drawing
  units, the square shown, ink and paper colours.
* `Bitmap`, `Bitmap.blank`, `Bitmap.get`, `Bitmap.darken`, `Bitmap.fillRect`, `Bitmap.blit`,
  `Bitmap.toRows`: grey images, `0` ink and `255` paper, top row first.
* `ratToFloat`, `fitSize`: a rational as a float; the pixel size of a picture.
-/

namespace Ink

/-! ## SVG trees -/

namespace Svg

/-- A standalone SVG document. -/
def document (n : Xml) : String :=
  (n.attr "xmlns" "http://www.w3.org/2000/svg").render ++ "\n"

/-- An integer square. -/
def square (x y s : Int) (fill : String) : Xml :=
  .elem "rect" [("x", toString x), ("y", toString y), ("width", toString s),
    ("height", toString s), ("fill", fill)] []

end Svg

open Svg

/-! ## Style -/

/-- Which part of the plane a construction is shown in (always a square). -/
inductive View
  /-- The canvas `[0, 1]²`. -/
  | canvas
  /-- The drawing's bounding box with a margin. -/
  | fit
  /-- A square of the given side centred on the drawing: the same scale for every drawing. -/
  | centered (side : Rat)
  /-- The square with lower-left corner `(x, y)` and the given side. -/
  | square (x y side : Rat)
  deriving Repr

/-- How a drawing is rendered. -/
structure Style where
  /-- Pixels per side of the output (the longer side, for lattice ink and icons). -/
  size : Nat := 256
  /-- Pen width of a construction, in drawing units (the canvas has side `1`). Icons carry
  their own stroke widths and ignore it. -/
  pen : Rat := 1 / 32
  /-- The part of the plane a construction is shown in. -/
  view : View := .canvas
  /-- Colour of the ink (SVG and infoview; PNG output is grey). An icon's `currentColor`. -/
  ink : String := "black"
  /-- Colour of the paper, or `none` for a transparent background. -/
  paper : Option String := some "white"
  canvas : Option Size := none
  aspect : Aspect := .meet
  deriving Repr

def Style.dimensions (s : Style) := s.canvas.getD (.square s.size)

/-- The paper as a background rectangle, if any. -/
def Style.background (s : Style) (x y w h : Int) : List Xml :=
  match s.paper with
  | some c => [.elem "rect" [("x", toString x), ("y", toString y), ("width", toString w),
      ("height", toString h), ("fill", c)] []]
  | none => []

/-- An `<svg>` element of the given pixel size showing a view box. -/
def svgFrame (w h : Nat) (vx vy vw vh : Int) (children : List Xml) : Xml :=
  .elem "svg" [("width", toString w), ("height", toString h),
    ("viewBox", s!"{vx} {vy} {vw} {vh}")] children

/-- The pixel size of a `w × h` picture whose longer side is `size`. -/
def fitSize (size w h : Nat) : Nat × Nat :=
  if w ≤ h then (max 1 (size * w / max h 1), size) else (size, max 1 (size * h / max w 1))

/-! ## Bitmaps -/

/-- A grey image, row-major and top row first: `0` is ink, `255` is paper. -/
structure Bitmap where
  width : Nat
  height : Nat
  data : ByteArray

namespace Bitmap

/-- A blank sheet of paper. -/
def blank (w h : Nat) (paper : UInt8 := 255) : Bitmap := ⟨w, h, ⟨Array.replicate (w * h) paper⟩⟩

/-- The shade at column `x`, row `y` (paper outside the image). -/
def get (b : Bitmap) (x y : Nat) : UInt8 :=
  if x < b.width ∧ y < b.height then b.data.get! (y * b.width + x) else 255

/-- Darken one pixel to at most `v`. -/
def darken (b : Bitmap) (x y : Nat) (v : UInt8) : Bitmap :=
  if x < b.width ∧ y < b.height then
    let i := y * b.width + x
    if v < b.data.get! i then { b with data := b.data.set! i v } else b
  else b

/-- Fill a rectangle with ink. -/
def fillRect (b : Bitmap) (x y w h : Nat) (shade : UInt8 := 0) : Bitmap := Id.run do
  let mut data := b.data
  for j in [y:y + h] do
    for i in [x:x + w] do
      if i < b.width && j < b.height then data := data.set! (j*b.width+i) shade
  return {b with data}

/-- Copy `src` into `b` with its top-left corner at `(x, y)`. -/
def blit (b src : Bitmap) (x y : Nat) : Bitmap := Id.run do
  let mut data := b.data
  for j in [0:src.height] do
    for i in [0:src.width] do
      if x+i < b.width && y+j < b.height then
        data := data.set! ((y+j)*b.width+x+i) (src.get i j)
  return {b with data}

/-- The image as text, top row first: `█` for ink, `·` for paper (useful with `#eval`). -/
def toRows (b : Bitmap) : String :=
  "\n".intercalate <| (List.range b.height).map fun y =>
    String.ofList <| (List.range b.width).map fun x => if b.get x y < 128 then '█' else '·'

end Bitmap

/-- A rational as a float, scaling large numerators and denominators together to avoid `∞ / ∞ = NaN`. -/
def ratToFloat (q : Rat) : Float :=
  let an := q.num.natAbs
  let d := q.den
  let bits := max an.log2 d.log2
  if bits < 500 then
    Float.ofInt q.num / d.toFloat
  else
    let shift := bits - 500
    let v := (an >>> shift).toFloat / (d >>> shift).toFloat
    if q.num < 0 then -v else v

end Ink
