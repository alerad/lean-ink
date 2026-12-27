import Ink.Construction.Compose
import Ink.Graphics

namespace Ink
/-- The square shown, as lower-left corner and side. -/
def Style.square (s : Style) (t : Term) : ℚ × ℚ × ℚ :=
  match s.view, t.bbox with
  | .canvas, _ => (0, 0, 1)
  | .square x y side, _ => (x, y, side)
  | .fit, some (x₀, y₀, x₁, y₁) =>
    let side := max (x₁ - x₀) (y₁ - y₀)
    let m := s.pen + side / 16
    ((x₀ + x₁) / 2 - side / 2 - m, (y₀ + y₁) / 2 - side / 2 - m, side + 2 * m)
  | .centered side, some (x₀, y₀, x₁, y₁) =>
    ((x₀ + x₁) / 2 - side / 2, (y₀ + y₁) / 2 - side / 2, side)
  | _, none => (0, 0, 1)

def Prim.toContour : Prim → Contour
  | .seg a b => ⟨a,[.line b],false⟩
  | .cubic c => ⟨c.p0,[.cubic c.p1 c.p2 c.p3],false⟩

def Term.toShape (t : Term) (pen : ℚ) (paint : Paint := {}) : Shape :=
  { contours := t.prims.map Prim.toContour
    xf := [.matrix 1 0 0 (-1) 0 0]
    fill := none
    stroke := some {paint, width := pen, cap := .round, join := .round} }

private def viewport (s : Style) (t : Term) : ℚ × ℚ × ℚ × ℚ :=
  let (x,y,side) := s.square t
  if side > 0 then (x,-(y+side),side,side) else (x-1/2,-y-1/2,1,1)

def Term.toIcon (t : Term) (s : Style := {}) : Icon :=
  ⟨viewport s t,[t.toShape s.pen]⟩

instance : Drawable Term := Drawable.ofIcon fun s t => t.toIcon s

/-- A construction with its own pen and ink. -/
structure Layer where
  term : Term
  /-- Pen width in drawing units. -/
  pen : ℚ := 1 / 32
  /-- Colour of the ink (SVG and infoview). -/
  ink : Paint := {}

/-- Constructions drawn over each other in one view, the first at the bottom. -/
structure Layers where
  layers : List Layer

/-- All layers as one construction: it decides the view. -/
def Layers.all (L : Layers) : Term := .ofList (L.layers.map (·.term))

def Layers.toIcon (ls : Layers) (s : Style := {}) : Icon :=
  let pen := ls.layers.foldl (fun w l => max w l.pen) s.pen
  ⟨viewport {s with pen} ls.all, ls.layers.map fun l => l.term.toShape l.pen l.ink⟩

instance : Drawable Layers := Drawable.ofIcon fun s ls => ls.toIcon s
end Ink
