import Ink.Graphics.Text.Basic
import Ink.Graphics.Parse
import Std.Data.HashMap

namespace Ink
structure Glyph where
  contours : List Contour
  advance : Rat
  bounds : Rect Rat

structure VectorFont where
  unitsPerEm : Nat
  ascent : Rat
  descent : Rat
  lookup : Char → Option Glyph
  kerning : Char → Char → Rat := fun _ _ => 0

private def number (s : String) : Rat := (s.toInt?.getD 0 : Int)
private def glyphs : Std.HashMap Nat Glyph :=
  ((include_str "../../../assets/fonts/dejavu/sans.txt").splitOn "\n").foldl (fun m row =>
    match row.splitOn "|" with
    | [c,a,x,y,u,v,path] =>
      m.insert (c.toNat?.getD 0) ⟨(Svg.pathData path).1,number a,
        ⟨number x,number y,number u-number x,number v-number y⟩⟩
    | _ => m) {}

private def pairs : Std.HashMap (Nat × Nat) Rat :=
  ((include_str "../../../assets/fonts/dejavu/kern.txt").splitOn "\n").foldl (fun m row =>
    match row.splitOn "|" with
    | [a,b,k] => m.insert (a.toNat?.getD 0,b.toNat?.getD 0) (number k)
    | _ => m) {}

/-- Embedded DejaVu Sans subset, including the standard number sets ℕ ℤ ℚ ℝ ℂ. -/
def bundled : VectorFont :=
  ⟨2048,1901,483,fun c => glyphs[c.toNat]?,fun a b => pairs.getD (a.toNat,b.toNat) 0⟩

namespace VectorFont
abbrev Run := List (Rat × Glyph)

def gap (v : VectorFont) (k spacing : Rat) : Option Char → Option Char → Rat
  | some a,some b => spacing + k*v.kerning a b
  | _,_ => 0

def place (v : VectorFont) (k spacing : Rat) (prev : Option Char) (x : Rat) (acc : Run) :
    List Char → Rat × Run
  | [] => (x,acc.reverse)
  | c::cs =>
    let g := ((v.lookup c).orElse fun _ => v.lookup '�').getD ⟨[],0,⟨0,0,0,0⟩⟩
    let start := x + v.gap k spacing prev (some c)
    v.place k spacing (some c) (start+k*g.advance) ((start,g)::acc) cs

def boxes (k : Rat) (gs : Run) : List (Box2 Rat) :=
  gs.filterMap fun (x,g) =>
    let r := g.bounds
    if g.contours.isEmpty then none else some ⟨x+k*r.x,k*r.y,x+k*r.right,k*r.bottom⟩

def envelope : List (Box2 Rat) → Box2 Rat
  | [] => ⟨0,0,0,0⟩
  | b::bs => bs.foldl Box2.union b

def run (v : VectorFont) (f : Font) (s : String) (spacing : Rat) : TextMetrics × Run :=
  let k := f.size / v.unitsPerEm
  let (x,gs) := v.place k spacing none 0 [] s.toList
  let b := envelope (boxes k gs)
  (⟨x,k*v.ascent,k*v.descent,⟨b.minX,b.minY,b.width,b.height⟩⟩,gs)
end VectorFont

instance : TextMeasurer VectorFont := ⟨fun v f s k => (v.run f s k).1⟩

def Text.origin (t : Text) (m : TextMetrics) : Pt :=
  (t.position.1 - match t.style.anchor with
    | .start => 0 | .middle => m.advance/2 | .end => m.advance,
   t.position.2 + match t.style.baseline with
    | .top => m.ascent | .middle => (m.ascent-m.descent)/2
    | .alphabetic => 0 | .bottom => -m.descent)

/-- Batch the entire line into one compound path for native scan conversion. -/
def Text.toShapes (t : Text) (v : VectorFont := bundled) : List Shape :=
  let (m,gs) := v.run t.style.font t.content t.style.letterSpacing
  let (x,y) := t.origin m
  let k := t.style.font.size / v.unitsPerEm
  let cs := gs.flatMap fun (dx,g) =>
    let move := fun (p : Pt) => (p.1+dx/k,p.2)
    g.contours.map fun c => {c with start := move c.start, segs := c.segs.map fun
      | .line p => .line (move p)
      | .quad a p => .quad (move a) (move p)
      | .cubic a b p => .cubic (move a) (move b) (move p)
      | .arc a b r l s p => .arc a b r l s (move p)}
  [{contours := cs, fill := some t.style.paint,
    xf := [.rotate t.rotation t.position.1 t.position.2,.matrix k 0 0 k x y]}]
end Ink
