import Ink.Graphics.Text.Vector

namespace Ink.Text
variable {F : Type} [TextMeasurer F]

def measure (t : Text) (v : F) :=
  TextMeasurer.measure v t.style.font t.content t.style.letterSpacing

/-- Conservative for rotated runs (L1 radius around the rotation pivot). -/
def bounds (t : Text) (v : F) : Rect Rat :=
  let m := t.measure v
  let (x,y) := t.origin m
  let b := m.bounds.translate x y
  if t.rotation == 0 then b else
  let (u,w) := t.position
  let r := max (max (u-b.x) (b.right-u)) 0 + max (max (w-b.y) (b.bottom-w)) 0
  ⟨u-r,w-r,2*r,2*r⟩

def centerIn (t : Text) (v : F) (r : Rect Rat) :=
  let b := (t.bounds v).center
  {t with position := (t.position.1+(r.center.1-b.1),t.position.2+(r.center.2-b.2))}

def fit (t : Text) (v : F) (r : Rect Rat) :=
  let b := t.bounds v
  let ratio := fun (a d : Rat) => if d > 0 then max 0 (a/d) else 1
  let k := min 1 (min (ratio r.width b.width) (ratio r.height b.height))
  let small := {t with style.font.size := t.style.font.size*k, style.letterSpacing := t.style.letterSpacing*k}
  small.centerIn v r

def truncate (t : Text) (v : F) (width : Rat) : Text := Id.run do
  if (t.measure v).advance ≤ width then return t
  let mut out := {t with content := ""}
  for i in [:t.content.length] do
    let next := {t with content := (t.content.take i).toString ++ "…"}
    if (next.measure v).advance ≤ width then out := next
  return out

def wrap (t : Text) (v : F) (width : Rat) : List Text := Id.run do
  let mut line := ""
  let mut lines := []
  for word in t.content.splitOn " " do
    let s := if line.isEmpty then word else line ++ " " ++ word
    if !line.isEmpty && (Text.measure {t with content := s} v).advance > width then
      lines := line :: lines
      line := word
    else line := s
  let m := t.measure v
  return (line::lines).reverse.zipIdx.map fun (s,i) =>
    {t with content := s,position := (t.position.1,t.position.2+i*(m.ascent+m.descent))}
end Ink.Text

namespace Ink.Text
def translate (t : Text) (dx dy : Rat) :=
  {t with position := (t.position.1+dx,t.position.2+dy)}

/-- Check the actual remeasured bounds, even for nonlinear external metrics. -/
def fit? {F : Type} [TextMeasurer F] (t : Text) (v : F) (r : Rect Rat) : Option Text :=
  let u := t.fit v r
  let b := u.bounds v
  if r.contains (b.x,b.y) ∧ r.contains (b.right,b.bottom) then some u else none
end Ink.Text
