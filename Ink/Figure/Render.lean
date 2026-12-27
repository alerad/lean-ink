import Mathlib.Data.Rat.Floor
import Ink.Figure.Meaning
import Ink.Figure.Scene
import Ink.Graphics
import Ink.Core.Box

namespace Ink
variable {K R : Type}
namespace Camera
abbrev Box := Pt × Pt
def sqrtQ (q : ℚ) : ℚ :=
  let n := Nat.sqrt (q.num.toNat * q.den * 10^16)
  (n : ℚ) / (q.den * 10^8)

private def circleCorners (c : Circle ℚ) : List Pt :=
  let r := sqrtQ c.r2
  [(c.center.x-r,c.center.y-r),(c.center.x+r,c.center.y+r)]

def corners : Geometry ℚ → List Pt
  | .point p => [(p.x,p.y)]
  | .arc a =>
    if a.start = a.finish then [a.start.toProd] else
    let c := a.circle.center
    let r := sqrtQ a.circle.r2
    -- Only cardinal extrema on the selected side of the chord can enlarge the box.
    let axes : List (Point ℚ) := [⟨c.x+r,c.y⟩,⟨c.x-r,c.y⟩,⟨c.x,c.y+r⟩,⟨c.x,c.y-r⟩]
    let inside := axes.filter fun p => match a.direction with
      | .clockwise => decide (0 ≤ orient a.start a.finish p)
      | .counterclockwise => decide (orient a.start a.finish p ≤ 0)
    (a.start :: a.finish :: inside).map Point.toProd
  | .circle c => circleCorners c
  | .line l =>
    let t := l.c / (l.a^2+l.b^2)
    [(l.a*t,l.b*t)]
  | .segment a b | .ray a b => [(a.x,a.y),(b.x,b.y)]
  | .cubic a b c d => [a,b,c,d].map fun p => (p.x,p.y)

def fit (ps : List Pt) : Box :=
  match Box2.ofPoints ps with
  | none => ((-1,-1),(1,1))
  | some b => ((b.minX,b.minY),(b.maxX,b.maxY))

structure Frame where
  x : ℚ
  y : ℚ
  side : ℚ
  size : ℚ

def frame (n : Nat) (box : Box) (zoom padding : ℚ) : Frame :=
  let ((x,y),(u,v)) := box
  let w := max |u-x| |v-y|
  let side := (if w > 0 then w else 2) * padding / (if zoom > 0 then zoom else 1)
  ⟨(x+u-side)/2,(y+v-side)/2,side,max 1 n⟩

def Frame.screen (v : Frame) (p : Point ℚ) : Pt :=
  ((p.x-v.x)*v.size/v.side,(v.y+v.side-p.y)*v.size/v.side)
def Frame.world (v : Frame) (p : Pt) : Point ℚ :=
  ⟨v.x+p.1*v.side/v.size,v.y+v.side-p.2*v.side/v.size⟩
theorem Frame.roundtrip (v : Frame) (p : Point ℚ) (hs : v.side ≠ 0) (hn : v.size ≠ 0) :
    v.world (v.screen p) = p := by
  ext <;> simp [world,screen] <;> field_simp <;> ring

/-- The exact centerline part of compilation commutes with evaluation,
before display rounding. These are the endpoints and controls used by contour. -/
def Frame.screenPoint (v : Frame) (p : Point ℚ) := Point.ofProd (v.screen p)

theorem Frame.screen_lerp (v : Frame) (a b : Point ℚ) (t : ℚ) :
    v.screenPoint (a.lerp b t) = (v.screenPoint a).lerp (v.screenPoint b) t := by
  ext <;> simp [screenPoint, Point.ofProd, screen, Point.lerp, div_eq_mul_inv] <;> ring

theorem Frame.screen_cubic (v : Frame) (c : Cubic (Point ℚ)) (t : ℚ) :
    v.screenPoint (c.evalWith Point.lerp t) =
      (c.map v.screenPoint).evalWith Point.lerp t :=
  c.evalWith_map _ _ _ v.screen_lerp t

/-- Clip the parametrized line p+t*d, optionally restricting to the forward ray. -/
def clip (v : Frame) (p d : Point ℚ) (forward : Bool) : Option Contour := do
  let xs := if d.x = 0 then [] else [(v.x-p.x)/d.x,(v.x+v.side-p.x)/d.x]
  let ys := if d.y = 0 then [] else [(v.y-p.y)/d.y,(v.y+v.side-p.y)/d.y]
  let atT := fun t => v.screen ⟨p.x+t*d.x,p.y+t*d.y⟩
  let ts := ((if forward then [0] else []) ++ xs ++ ys).filter fun t =>
    let (x,y) := atT t
    decide (0 ≤ x ∧ x ≤ v.size ∧ 0 ≤ y ∧ y ≤ v.size) && (!forward || decide (0 ≤ t))
  let a ← ts.min?
  let b ← ts.max?
  return ⟨atT a,[.line (atT b)],false⟩

def ringPath (p : Pt) (r : ℚ) : Contour :=
  let a := (p.1-r,p.2)
  let b := (p.1+r,p.2)
  ⟨a,[.arc r r 0 false true b,.arc r r 0 false true a],true⟩

def contour (v : Frame) (radius : ℚ) : Geometry ℚ → Option Contour
  | .point p => some (ringPath (v.screen p) radius)
  | .circle c => if c.r2 < 0 then none else
      some (ringPath (v.screen c.center) (sqrtQ c.r2 * v.size / v.side))
  | .arc a =>
    if a.circle.r2 < 0 || a.start == a.finish then none else
    let r := sqrtQ a.circle.r2 * v.size / v.side
    let cw := a.direction == .clockwise
    let z := orient a.start a.finish a.circle.center
    let large := if cw then decide (0 < z) else decide (z < 0)
    -- Screen y points down, so positive SVG sweep is clockwise.
    some ⟨v.screen a.start,[.arc r r 0 large cw (v.screen a.finish)],false⟩
  | .segment a b => some ⟨v.screen a,[.line (v.screen b)],false⟩
  | .cubic a b c d => some ⟨v.screen a,[.cubic (v.screen b) (v.screen c) (v.screen d)],false⟩
  | .ray a b => clip v a ⟨b.x-a.x,b.y-a.y⟩ true
  | .line l =>
    let k := l.c / (l.a^2+l.b^2)
    clip v ⟨l.a*k,l.b*k⟩ ⟨-l.b,l.a⟩ false

structure Item (R : Type) where
  mark : Mark ℚ R
  shape : Shape
  anchor : Pt
  occurrence : Nat

private def compileDrawing (v : Frame) (d : Figure ℚ R) : List (Item R) :=
  d.marks.zipIdx.filterMap fun (m,i) => do
    let path ← contour v m.radius m.geom
    let dot := match m.geom with | .point _ => true | _ => false
    let anchor := match m.geom with | .point p => v.screen p | _ => path.start
    let shape : Shape := {
      contours := [path]
      fill := if dot then some m.pen.paint else none
      stroke := if dot then none else some m.pen}
    return ⟨m,shape,anchor,i⟩

end Camera

private def issuesFor (s : Scene ℚ R) : List String :=
  let issues := s.drawing.marks.zipIdx.filterMap fun (m,i) =>
    match m.geom with
    | .circle c => if c.r2 < 0 then some s!"{i}: negative projected radius squared" else none
    | .arc a =>
      -- Diagnostics see rounded observations, not the original field elements.
      let near := fun p => decide (|dist2 a.circle.center p - a.circle.r2| ≤ |a.circle.r2| / 10^6)
      if near a.start && near a.finish then none else some s!"{i}: arc endpoints off projected circle"
    | .line l => if l.a == 0 && l.b == 0 then some s!"{i}: degenerate line" else none
    | .ray a b => if a == b then some s!"{i}: coincident ray endpoints" else none
    | _ => none
  if s.zoom ≤ 0 then "nonpositive zoom" :: issues else issues

structure CompiledScene (R : Type) where
  camera : Camera.Frame
  size : Nat
  items : List (Camera.Item R)
  diagnostics : List String

def Camera.compileProjected (s : Scene ℚ R) (n : Nat) : CompiledScene R :=
  let v := match s.bounds with
    | some box => frame n box s.zoom 1
    | none => frame n (fit (s.drawing.geometry.flatMap corners)) s.zoom (5/4)
  ⟨v,n,compileDrawing v s.drawing,issuesFor s⟩

def Camera.compile (s : Scene K R) (n : Nat) := compileProjected s.projected n

/-- Compiled paths are exactly the successful projections, in paint order.
The specification includes clipping, point radius and rational square-root approximation. -/
theorem Camera.compile_paths (s : Scene K R) (n : Nat) :
    let c := Camera.compile s n
    c.items.flatMap (fun i => i.shape.contours) =
      s.projected.drawing.marks.filterMap (fun m => Camera.contour c.camera m.radius m.geom) := by
  let v := (Camera.compile s n).camera
  suffices h : ∀ d : Figure ℚ R, (Camera.compileDrawing v d).flatMap (fun i => i.shape.contours) =
      d.marks.filterMap (fun m => Camera.contour v m.radius m.geom) from h _
  intro d
  unfold Camera.compileDrawing
  generalize (0 : Nat) = idx
  induction d.marks generalizing idx with
  | nil => simp
  | cons m ms ih =>
    cases he : Camera.contour v m.radius m.geom <;> simp [List.zipIdx, he] <;> exact ih (idx+1)

def Scene.diagnostics (s : Scene K R) := issuesFor s.projected

def CompiledScene.toIcon (c : CompiledScene R) := Icon.ofShapes c.size (c.items.map Camera.Item.shape)

def CompiledScene.svg (c : CompiledScene R) (s : Style) (ids : R → String) : Xml :=
  let n := c.size
  let items := c.items
  let table := items.toArray
  let tag := fun (i : Camera.Item R) (node : Xml) =>
    Xml.elem "g" [("data-refs",String.intercalate " " (i.mark.refs.map ids)),
      ("data-layer",i.mark.layer),("data-occ",toString i.occurrence)] [node]
  let body := c.toIcon.svgNodeWith n n s.ink none (fun j node =>
    match table[j]? with
    | some item => tag item node
    | none => node) (some 4)
  let labels := items.filterMap fun item =>
    if item.mark.label.isEmpty then none else
    let x := min (n - (item.mark.label.length * 8 + 3)) ((⌊item.anchor.1⌋ : ℤ).toNat + 7)
    let y := max 14 (min (n-2) (if item.anchor.2 > (n : ℚ)/2 then (⌊item.anchor.2⌋ : ℤ).toNat + 19 else (⌊item.anchor.2⌋ : ℤ).toNat - 10))
    some (tag item (.elem "text" [("x",toString x),("y",toString y),
      ("font-size","14"),("fill",s.ink),("opacity",Decimal.rounded 4 item.mark.pen.paint.opacity)] [.text item.mark.label]))
  svgFrame n n 0 0 n n (s.background 0 0 n n ++ [body] ++ labels)
def CompiledScene.bitmap (c : CompiledScene R) (s : Style) :=
  iconBitmap {s with size := c.size} c.toIcon

def Camera.fitDeferred {α : Type} (xs : List α) (get : α → Scene ℚ R) : Camera.Box :=
  let bounds := xs.foldl (fun (acc : Option (Box2 ℚ)) x =>
    match Box2.ofPoints ((get x).drawing.geometry.flatMap Camera.corners) with
    | none => acc
    | some b => some ((acc.getD b).union b)) none
  match bounds with
  | none => ((-1,-1),(1,1))
  | some b => ((b.minX,b.minY),(b.maxX,b.maxY))

def Camera.fitMany (scenes : List (Scene ℚ R)) : Camera.Box := Camera.fitDeferred scenes id

/-- Lock comparison panels to the same world window. -/
def Panels.shared (p : Panels R) : Panels R :=
  let box := Camera.fitMany (p.items.map Prod.snd)
  {p with items := p.items.map fun (name,s) => (name,{s with bounds := some box, zoom := 4/5})}
def stages [Projection K] (ds : List (String × Figure K R)) : Panels R :=
  (Panels.mk (ds.map (fun (n,d) => (n,d.scene.projected))) true true).shared

instance : Drawable (Scene K R) where
  svg s d := (Camera.compile d s.size).svg s (fun _ => "")
  bitmap s d := (Camera.compile d s.size).bitmap s
instance [Projection K] : Drawable (Figure K R) where
  svg s d := Drawable.svg s d.scene
  bitmap s d := Drawable.bitmap s d.scene
instance : Drawable (Panels R) where
  svg s p := Drawable.svg s p.sheet
  bitmap s p := Drawable.bitmap s p.sheet

instance (priority := low) {α : Type} [ToFigure K α] [Projection K] : Drawable α where
  svg s a := Drawable.svg s (draw a)
  bitmap s a := Drawable.bitmap s (draw a)
end Ink
