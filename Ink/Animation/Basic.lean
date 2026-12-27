import Ink.Motion
import Ink.Figure.Meaning
namespace Ink
variable {K R : Type}
instance : Interpolate (Point ℚ) := ⟨fun a b t => a.lerp b t.val⟩
instance : LawfulInterpolate (Point ℚ) where
  left a b := by change a.lerp b 0 = a; ext <;> simp [Point.lerp]
  right a b := by change a.lerp b 1 = b; ext <;> simp [Point.lerp]

namespace Animation
/-- Reveal the exact initial subcurve, not a polygonal trace. -/
def drawCubic (c : Cubic (Point ℚ)) : Animation (Figure ℚ) := fun t =>
  let d := (c.split Point.lerp t.val).1
  mark (.cubic d.p0 d.p1 d.p2 d.p3)

def trace (a : Animation (Point ℚ)) (n : Nat) : Animation (Figure ℚ) :=
  ofFn fun t => Figure.polyline ((List.range (n+1)).map fun i => a (Time.clamp (t*i/n)))
def reveal (d : Figure K R) : Animation (Figure K R) :=
  ofFn fun t => ⟨d.marks.take ⌊t*(d.marks.length+1)⌋₊⟩

variable [Field K] [LinearOrder K] (x y : Animation (Figure K R))
def sweptSupport := Motion.swept x Figure.support
theorem sample_support_subset (t : Time) : (x t).support ⊆ x.sweptSupport :=
  Set.subset_iUnion (fun t => (x t).support) t
theorem sweptSupport_constant (d : Figure K R) : (constant d).sweptSupport = d.support := by
  exact Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.Subset.rfl)
    ((constant d).sample_support_subset Time.start)
theorem sweptSupport_add : (x+y).sweptSupport = x.sweptSupport ∪ y.sweptSupport := by
  ext p
  simp [sweptSupport, Motion.swept, exists_or]
theorem sweptSupport_retime_subset (e : Easing) : (x.retime e).sweptSupport ⊆ x.sweptSupport :=
  Motion.swept_precomp_subset x Figure.support e
theorem sweptSupport_retime_eq (e : Easing) (h : Function.Surjective e) :
    (x.retime e).sweptSupport = x.sweptSupport := Motion.swept_precomp_eq x Figure.support e h
theorem sweptSupport_reverse : x.reverse.sweptSupport = x.sweptSupport :=
  x.sweptSupport_retime_eq _ Easing.reverse_involutive.surjective
end Animation
end Ink
