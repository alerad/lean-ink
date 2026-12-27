import Ink.Animation.Basic
import Ink.Figure.Subdivision

namespace Ink.Animation
theorem sweptSupport_drawCubic (c : Cubic (Point ℚ)) :
    (drawCubic c).sweptSupport = c.evalWith Point.lerp '' Set.Icc 0 1 := by
  have frame (u : Time) : (drawCubic c u).support =
      (c.split Point.lerp u.val).1.evalWith Point.lerp '' Set.Icc 0 1 := by
    simp [drawCubic, Figure.support, Figure.geometry, mark, Geometry.support]
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun u => ?_
    rw [frame]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨u.val*t, ⟨mul_nonneg u.property.1 ht.1,
      (mul_le_of_le_one_right u.property.1 ht.2).trans u.property.2⟩,
      (c.eval_split_left u.val t).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    apply (drawCubic c).sample_support_subset Time.finish
    rw [frame]
    exact ⟨t, ht, by rw [Cubic.eval_split_left]; simp [Time.finish]⟩
end Ink.Animation

namespace Ink.Animation
variable {R : Type}

/-- Real spatial interpretation at every rational time, not just rendered frames. -/
noncomputable def sweptRealSupport (a : Animation (Figure ℚ R)) :=
  Motion.swept a Figure.realSupport

theorem sweptRealSupport_subset (a : Animation (Figure ℚ R)) (b : RealAnimation (Figure ℝ R))
    (h : ∀ t, (a t).mapScalars (fun q : ℚ => (q : ℝ)) = b (Time.toReal t)) :
    sweptRealSupport a ⊆ Motion.swept b Figure.support := by
  unfold sweptRealSupport Motion.swept
  apply Set.iUnion_subset
  intro t
  unfold Figure.realSupport
  rw [h]
  exact Set.subset_iUnion (fun u => (b u).support) _
end Ink.Animation
