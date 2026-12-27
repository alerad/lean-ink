import Ink
open Ink
namespace LensDemo
def A : Point ℚ := ⟨-3,0⟩
def B : Point ℚ := ⟨3,0⟩
def P : Point ℚ := ⟨0,4⟩
def Q : Point ℚ := ⟨0,-4⟩
def C := Circle.through A P
def D := Circle.through B P
#draw P
#draw (draw C + draw D)
theorem upper : C.On P ∧ D.On P :=
  ⟨Circle.on_through A P, Circle.on_through B P⟩
example : C.r2 = 25 := by decide +kernel
theorem intersections (X : Point ℚ) :
    C.On X ∧ D.On X ↔ X = P ∨ X = Q := by
  constructor
  · intro ⟨h,k⟩
    obtain ⟨x,y⟩ := X
    norm_num [C,D,A,B,P,Circle.On,Circle.through,dist2] at h k
    have hx : x = 0 := by linarith
    subst x
    have hy : (y - 4) * (y + 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp hy with e | e
    · left; ext <;> norm_num [P]; linarith
    · right; ext <;> norm_num [Q]; linarith
  · rintro (rfl|rfl) <;> decide +kernel

def lens := figure [(draw C).blue, (draw D).purple, (Ink.segment A B).gray.dashed,
  (Ink.segment P Q).red, (point A).label "A", (point B).label "B",
  (point P).red.label "P", (point Q).red.label "Q"]
#draw lens
example (d : Figure ℚ) : d.blue.dashed.geometry = d.geometry := by simp
example (d : Figure ℚ) : d.red.support = d.support := by simp
example (d : Figure ℚ) : d.turn 4 = d := by simp
example (d : Figure ℚ) : d.reflectHorizontal.reflectHorizontal = d := by simp

def arrow := Figure.polyline [A,B,P]
def pinwheel := arrow + arrow.turn 1 + arrow.turn 2 + arrow.turn 3
example : (pinwheel.turn 1).support = pinwheel.support := by
  simp [pinwheel, Set.union_assoc, Set.union_comm]

variable {K L : Type}
structure Chord (K : Type) where
  left : Point K
  right : Point K
instance : ToFigure K (Chord K) where
  toFigure c := Ink.segment c.left c.right
def Chord.map (f : K → L) (c : Chord K) := Chord.mk (c.left.map f) (c.right.map f)
example (c : Chord K) (f : K → L) : draw (c.map f) = (draw c).mapScalars f := by rfl
variable [Field K] [Field L]
example (f : K →+* L) (c : Circle K) (p : Point K) :
    (c.map f).On (p.map f) ↔ c.On p := Circle.on_map_iff f c p
example (f : K →+* L) (c : Circle K) : (draw c).mapScalars f = draw (c.map f) := by simp
example (d : Figure K) (f : K →+* L) (ι : L →+* ℝ) :
    (d.mapScalars f).mapScalars ι = d.mapScalars (ι.comp f) := Figure.map_comp d f ι

inductive Vertex | a | b | p | q deriving DecidableEq, Repr
def named : Figure ℚ Vertex := figure [
  (point A).ref .a, (point B).ref .b, (point P).ref .p, (point Q).ref .q,
  (Ink.segment A P).refs [.a,.p], (Ink.segment B P).refs [.b,.p]]
example (f : ℚ → ℚ) : (named.mapScalars f).references = named.references := by simp
def scene := named.scene |>.describe .p "Upper intersection"
  |>.property .p "Coordinates" "(0,4)" |>.dependsOn .p [.a,.b]
  |>.dependsOn .q [.a,.b] |>.evidence .p ``upper
#explore (scene.beside scene.graph).linked
def story := stages [("Centers", points [A,B]), ("Circles", draw C + draw D), ("Lens", lens)]
#draw story.sheet
#explore story
#draw (lens.beside lens.reflectHorizontal)
#draw (lens.window (-8,-5) (8,5))
end LensDemo

namespace LensDemo
#draw (s := {size := 128}) lens
#draw (triangle A B P)
#draw (Chord.mk P Q)
#explore (named.beside named.reflectHorizontal).linked
#draw (scene.dependencies .p)
#guard (scene.closure .p).length == 3
#guard (named.only [.p]).marks.length == 3
#guard ((point P).ref Vertex.p + (point P).ref Vertex.q).references == [.p,.q]
#guard (Camera.compile (lineABC (0:ℚ) 0 1).scene 256).items.isEmpty
#guard (Camera.compile (lineABC (1:ℚ) 0 1).scene 256).items.length == 1
#guard (Camera.compile (circleSq A (-1)).scene 256).items.isEmpty
#guard (toSvg lens {size := 512}).contains ">P</text>"
#guard (toPng lens {size := 64}).size > 4096
#eval writeSvg "out/quickstart.svg" lens {size := 512}
#eval writePng "out/quickstart.png" lens {size := 256}
end LensDemo

namespace LensDemo
variable {K L R S : Type}
example (d : Figure K R) (f : K → L) : d.blue.mapScalars f = (d.mapScalars f).blue := by simp
example (a b : Figure K R) (f : K → L) : (a+b).mapScalars f = a.mapScalars f + b.mapScalars f := by simp
example (a b c : Figure K R) : a+b+c = a+(b+c) := add_assoc ..
example (a : Figure K R) : a + 0 = a := by simp
example (d : Figure K R) (f : K → L) (g : R → S) :
    (d.mapScalars f).mapRefs g = (d.mapRefs g).mapScalars f := d.map_mapRefs f g
example [Field K] [Field L] (f : K →+* L) (a b : Point K) :
    (Circle.through a b).map f = Circle.through (a.map f) (b.map f) := by simp
#guard (circleSq A (-1)).scene.diagnostics.length == 1
#guard (lens.zoom 0).diagnostics.length == 1
#guard (named.only [.p]).geometry.length == 3
#guard ((scene.dependsOn .a [.p]).closure .p).length == 3
#draw (lens.translate (2,3))
#draw (lens.seenFrom ⟨id⟩)
#draw (lens.orbit id 2)
#draw (Figure.bezier ⟨A,P,B,Q⟩)
end LensDemo

namespace DependencyLayout
private def diamond := (0 : Figure ℚ String).scene.dependsOn "D" ["B","C"]
  |>.dependsOn "B" ["A"] |>.dependsOn "C" ["A"]

private def vertices (s : Scene ℚ String) : List (Point ℚ) :=
  s.graph.drawing.geometry.filterMap fun
    | .point p => some p
    | _ => none

#guard diamond.closure "D" == ["D","B","C","A"]
#guard diamond.closure "A" true == ["A","B","C","D"]
-- D → C must not pass through B.
#guard vertices diamond == [⟨0,2⟩,⟨-1/2,1⟩,⟨1/2,1⟩,⟨0,0⟩]
private def cyclic := diamond.dependsOn "A" ["D","A"]
#guard cyclic.closure "D" == diamond.closure "D"
#guard (vertices cyclic).eraseDups.length == 4
#guard cyclic.graph.edges == cyclic.edges
end DependencyLayout
