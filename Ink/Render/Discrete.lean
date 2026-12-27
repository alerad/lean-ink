import Ink.Discrete
import Ink.Graphics.Output

namespace Ink

/-- **A pixel image as SVG**: one unit square per inked pixel, top row first. -/
def pxSvg {n : ℕ} (s : Style) (A : Px n) : Xml :=
  let cells := (List.finRange n).flatMap fun r => (List.finRange n).filterMap fun c =>
    if A (c, r.rev) then some (Svg.square c.val r.val 1 s.ink) else none
  (svgFrame s.dimensions.width s.dimensions.height 0 0 n n (s.background 0 0 n n ++ cells)).attr
    "preserveAspectRatio" s.aspect.svg

/-! ## Lattice ink -/

/-- The bounding box of lattice ink: corner, width and height in cells (`1 × 1` when empty). -/
def latticeBox (G : LatticeInk) : ℤ × ℤ × ℕ × ℕ :=
  if G = ∅ then (0, 0, 1, 1)
  else (Lattice.minX G, Lattice.minY G, (Lattice.maxX G - Lattice.minX G + 1).toNat,
    (Lattice.maxY G - Lattice.minY G + 1).toNat)

/-- **Lattice ink as SVG**: one unit square per inked cell, in the bounding box, `y` down. -/
def latticeSvg (s : Style) (G : LatticeInk) : Xml :=
  let (x, y, w, h) := latticeBox G
  let (pw, ph) := fitSize s.size w h
  let cells := (List.range h).flatMap fun j => (List.range w).filterMap fun i =>
    let p : ℤ × ℤ := (x + i, y + j)
    if p ∈ G then some (Svg.square p.1 p.2 1 s.ink) else none
  let d := s.canvas.getD ⟨pw,ph⟩
  (svgFrame d.width d.height x y w h (s.background x y w h ++ cells)).attr
    "preserveAspectRatio" s.aspect.svg

/-! ## Pixel images and lattice ink -/

private def renderCells (s : Style) (w h : Nat) (cells : List (Nat × Nat)) : Bitmap :=
  let contours := cells.map fun (i,j) =>
    let x : Rat := i
    let y : Rat := j
    Contour.mk (x,y) [.line (x+1,y),.line (x+1,y+1),.line (x,y+1)] true
  iconBitmap s ⟨(0,0,max 1 w,max 1 h),[{contours}]⟩

/-- **A pixel image as pixels**: one solid block per inked pixel. -/
def pxBitmap {n : ℕ} (s : Style) (A : Px n) : Bitmap := Id.run do
  if s.canvas.isSome then
    return renderCells s n n ((List.finRange n).flatMap fun r => (List.finRange n).filterMap fun c =>
      if A (c,r.rev) then some (c.val,r.val) else none)
  let k := max 1 (s.size / max n 1)
  let shade := (inkGrey s.ink * 255).round.toUInt8
  let mut b := Bitmap.blank (n * k) (n * k) s.paperByte
  for r in List.finRange n do
    for c in List.finRange n do
      if A (c, r.rev) then b := b.fillRect (c.val * k) (r.val * k) k k shade
  return b

/-- **Lattice ink as pixels**: one solid block per inked cell, in the bounding box. -/
def latticeBitmap (s : Style) (G : LatticeInk) : Bitmap := Id.run do
  let (x, y, w, h) := latticeBox G
  if s.canvas.isSome then
    return renderCells s w h ((List.range h).flatMap fun (j : Nat) => (List.range w).filterMap fun (i : Nat) =>
      if ((x+i,y+j) : ℤ × ℤ) ∈ G then some (i,j) else none)
  let k := max 1 (s.size / max (max w h) 1)
  let shade := (inkGrey s.ink * 255).round.toUInt8
  let mut b := Bitmap.blank (w * k) (h * k) s.paperByte
  for j in List.range h do
    for i in List.range w do
      if ((x + i, y + j) : ℤ × ℤ) ∈ G then b := b.fillRect (i * k) (j * k) k k shade
  return b



instance {n : ℕ} : Drawable (Px n) := ⟨pxSvg, pxBitmap⟩

instance : Drawable LatticeInk := ⟨latticeSvg, latticeBitmap⟩

end Ink
