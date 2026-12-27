import Ink.Figure.Basic
import Ink.Graphics.Output

namespace Ink
variable {K R : Type}

/-- Numerical observation. Project squared radii before taking square roots. -/
class Projection (K : Type) where
  approx : K → ℚ
@[instance_reducible] def Projection.precomp {L : Type} (p : Projection L) (f : K → L) : Projection K :=
  ⟨p.approx ∘ f⟩
instance : Projection ℚ := ⟨id⟩
instance : Projection ℤ := ⟨fun z => z⟩

structure Scene (K : Type) (R : Type := Unit) where
  drawing : Figure K R
  observer : Projection K
  bounds : Option (Pt × Pt) := none
  zoom : ℚ := 1
  properties : List (R × String × String) := []
  edges : List (R × R) := []
  declarations : List (R × Lean.Name) := []

def Figure.seenFrom (d : Figure K R) (p : Projection K) : Scene K R := ⟨d,p,none,1,[],[],[]⟩
def Figure.scene [p : Projection K] (d : Figure K R) := d.seenFrom p
def Figure.window [Projection K] (d : Figure K R) (lo hi : Pt) :=
  {d.scene with bounds := some (lo,hi)}
def Figure.bound [Projection K] (d : Figure K R) (r : ℚ) := d.window (-r,-r) (r,r)
def Figure.zoom [Projection K] (d : Figure K R) (z : ℚ) := {d.scene with zoom := z}

namespace Scene
def property (s : Scene K R) (r : R) (k v : String) :=
  {s with properties := s.properties ++ [(r,k,v)]}
def describe (s : Scene K R) (r : R) (v : String) := s.property r "Description" v
def dependsOn (s : Scene K R) (r : R) (xs : List R) :=
  {s with edges := s.edges ++ xs.map (r,·)}
/-- A declaration link, not a proof that the declaration concerns this reference. -/
def evidence (s : Scene K R) (r : R) (n : Lean.Name) :=
  {s with declarations := (r,n)::s.declarations}
def related [BEq R] (s : Scene K R) (r : R) (reverse := false) : List R :=
  s.edges.filterMap fun (a,b) =>
    if reverse then if b == r then some a else none
    else if a == r then some b else none
def closure [BEq R] (s : Scene K R) (r : R) (reverse := false) :=
  Id.run do
    -- Stable breadth-first order, expanding each reference only once.
    let mut seen := #[r]
    for i in [:s.edges.length + 1] do
      let some x := seen[i]? | break
      for y in s.related x reverse do
        unless seen.contains y do seen := seen.push y
    return seen.toList
def dependencies [BEq R] (s : Scene K R) (r : R) :=
  {s with drawing := s.drawing.only (s.closure r)}
def dependents [BEq R] (s : Scene K R) (r : R) :=
  {s with drawing := s.drawing.only (s.closure r true)}
-- Peel prerequisites first. If a cycle prevents ranking, use points on a
-- strictly convex parabola so no straight edge runs through a third vertex.
private def layout [BEq R] (ids : List R) (edges : List (R × R)) :
    Bool × List (R × Point ℚ) := Id.run do
  let mut remaining := ids
  let mut pending := edges
  let mut placed := []
  for level in [:ids.length] do
    if remaining.isEmpty then break
    let (row, rest) := remaining.partition fun r => !pending.any (·.1 == r)
    if row.isEmpty then
      return (false, ids.zipIdx.map fun (r,i) =>
        let x := (i : ℚ) - (ids.length - 1 : Nat) / (2 : ℚ)
        (r, ⟨x, x*x / ids.length⟩))
    let mid := ((row.length - 1 : Nat) : ℚ) / 2
    for (r,i) in row.zipIdx do
      placed := (r, Point.mk ((i : ℚ) - mid) (level : ℚ)) :: placed
    remaining := rest
    pending := pending.filter fun e => !row.contains e.2
  return (true, placed)

private def graphArrow (a b : Point ℚ) : Figure ℚ :=
  let dx := a.x - b.x
  let dy := a.y - b.y
  let scale := 1 / (max (abs dx) (abs dy) * 24)
  let x := dx * scale
  let y := dy * scale
  let tip : Point ℚ := ⟨b.x+dx/4,b.y+dy/4⟩
  Ink.segment a b + Ink.segment tip ⟨tip.x+2*x-y,tip.y+2*y+x⟩ +
    Ink.segment tip ⟨tip.x+2*x+y,tip.y+2*y-x⟩

/-- Arrows point to prerequisites. Route long vertical spans outside the rows. -/
def graph [BEq R] [Repr R] (s : Scene K R) : Scene ℚ R :=
  let ids := (s.drawing.references ++ s.edges.flatMap fun (a,b) => [a,b]).eraseDups
  let (ranked, coords) := layout ids s.edges
  let pos := fun r => (coords.lookup r).getD ⟨0,0⟩
  let right := coords.foldl (fun m p => max m p.2.x) 0 + 1/2
  let edges := s.edges.zipIdx.map fun ((a,b),i) =>
    let p := pos a
    let q := pos b
    let path := if a == b then
        let u : Point ℚ := ⟨p.x+1/4,p.y+1/4⟩
        let v : Point ℚ := ⟨p.x-1/4,p.y+1/4⟩
        Ink.segment p u + Ink.segment u v + graphArrow v q
      else if ranked && p.y > q.y + 1 then
        let lane := right + (i : ℚ) / s.edges.length
        let u : Point ℚ := ⟨lane,p.y-1/2⟩
        let v : Point ℚ := ⟨lane,q.y+1/2⟩
        Ink.segment p u + Ink.segment u v + graphArrow v q
      else graphArrow p q
    path.gray.refs [a,b]
  let nodes := ids.map fun r => ((point (pos r)).blue.label (reprStr r)).ref r
  { drawing := figure (edges ++ nodes), observer := inferInstance,
    properties := s.properties, edges := s.edges, declarations := s.declarations }
def projected (s : Scene K R) : Scene ℚ R :=
  {s with drawing := s.drawing.mapScalars s.observer.approx, observer := inferInstance}
end Scene

theorem Figure.projected_mapScalars {L : Type} (d : Figure K R) (f : K → L) (p : Projection L) :
    ((d.mapScalars f).seenFrom p).projected = (d.seenFrom (p.precomp f)).projected := by
  simp [Scene.projected, seenFrom, map_comp, Projection.precomp]
  rfl

structure Panels (R : Type) where
  items : List (String × Scene ℚ R)
  link : Bool := false
  timeline : Bool := false
def Panels.linked (p : Panels R) := {p with link := true}
def Panels.sheet (p : Panels R) : Sheet (Scene ℚ R) := {items := p.items, cols := 2}
def Scene.beside {L : Type} (s : Scene K R) (t : Scene L R) : Panels R :=
  ⟨[("",s.projected),("",t.projected)],false,false⟩
def Figure.beside [Projection K] (a b : Figure K R) := a.scene.beside b.scene
end Ink
