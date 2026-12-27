import Ink.Discrete
import Ink.Graphics.Output

namespace Ink

/-- **A pixel image as SVG**: one unit square per inked pixel, top row first. -/
def pxSvg {n : ℕ} (s : Style) (A : Px n) : Xml :=
  let cells := (List.finRange n).flatMap fun r => (List.finRange n).filterMap fun c =>
    if A (c, r.rev) then some (Svg.square c.val r.val 1 s.ink) else none
  svgFrame s.size s.size 0 0 n n (s.background 0 0 n n ++ cells)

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
  svgFrame pw ph x y w h (s.background x y w h ++ cells)

/-! ## Pixel images and lattice ink -/

/-- **A pixel image as pixels**: one solid block per inked pixel. -/
def pxBitmap {n : ℕ} (s : Style) (A : Px n) : Bitmap := Id.run do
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
