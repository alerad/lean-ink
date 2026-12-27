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
  (List.range s.edges.length).foldl (fun seen _ =>
    (seen ++ seen.flatMap fun x => s.related x reverse).eraseDups) [r]
def dependencies [BEq R] (s : Scene K R) (r : R) :=
  {s with drawing := s.drawing.only (s.closure r)}
def dependents [BEq R] (s : Scene K R) (r : R) :=
  {s with drawing := s.drawing.only (s.closure r true)}
def graph [BEq R] [Repr R] (s : Scene K R) : Scene ℚ R :=
  let ids := (s.drawing.references ++ s.edges.flatMap fun (a,b) => [a,b]).eraseDups
  let pos := fun r => Point.mk (ids.idxOf r : ℚ) (if (s.related r).isEmpty then (1 : ℚ) else 0)
  let edges := s.edges.map fun (a,b) => (Ink.segment (pos a) (pos b)).gray.refs [a,b]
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
