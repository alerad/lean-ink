import Mathlib.Algebra.Order.Monoid.Prod
import Ink.Construction.Compose

namespace Ink
open Set

theorem Box2.mem_of_mem_points {K : Type} [LinearOrder K] {xs : List (K × K)}
    {b : Box2 K} {p : K × K} (h : ofPoints xs = some b) (hp : p ∈ xs) : b.contains p := by
  have aux (ys : List (K × K)) (a : Box2 K) (ha : a.contains p ∨ p ∈ ys) :
      (ys.foldl extend a).contains p := by
    induction ys generalizing a with
    | nil => simpa using ha
    | cons q qs ih =>
      apply ih
      simp only [List.mem_cons] at ha
      rcases ha with ha | rfl | hp
      · left
        simp only [contains, extend, union, singleton, min_le_iff, le_max_iff] at *
        tauto
      · left
        simp [contains, extend, union, singleton]
      · exact Or.inr hp
  cases xs with
  | nil => simp at hp
  | cons q qs =>
    simp only [ofPoints, Option.some.injEq] at h
    subst b
    apply aux
    rcases List.mem_cons.mp hp with rfl | h
    · left; simp [contains, singleton]
    · exact Or.inr h

/-- Every de Casteljau step stays in the same convex region. -/
theorem Cubic.curve_subset {c : Cubic (ℝ × ℝ)} {s : Set (ℝ × ℝ)} (hs : Convex ℝ s)
    (ha : c.p0 ∈ s) (hb : c.p1 ∈ s) (hc : c.p2 ∈ s) (hd : c.p3 ∈ s) : c.curve ⊆ s := by
  rintro _ ⟨t,ht,rfl⟩
  have step {a b : ℝ × ℝ} (h : a ∈ s) (k : b ∈ s) : AffineMap.lineMap a b t ∈ s :=
    hs.segment_subset h k (Wbtw.mem_segment ⟨t,ht,rfl⟩)
  exact step (step (step ha hb) (step hb hc)) (step (step hb hc) (step hc hd))

theorem Term.support_subset_bounds {t : Term} {x y u v : ℚ} (h : t.bbox = some (x,y,u,v)) :
    t.support ⊆ Icc (toR (x,y)) (toR (u,v)) := by
  unfold bbox at h
  obtain ⟨b,hb,he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := by simpa only [Prod.mk.injEq] using he
  rw [support_eq_prims]
  refine iUnion₂_subset fun p hp => ?_
  have mem (a) (ha : a ∈ p.points) :
      toR a ∈ Icc (toR (b.minX,b.minY)) (toR (b.maxX,b.maxY)) := by
    obtain ⟨l,r,d,u⟩ := Box2.mem_of_mem_points hb (List.mem_flatMap.mpr ⟨p,hp,ha⟩)
    exact ⟨⟨Rat.cast_le.mpr l,Rat.cast_le.mpr d⟩,⟨Rat.cast_le.mpr r,Rat.cast_le.mpr u⟩⟩
  cases p with
  | seg a b => exact (convex_Icc _ _).segment_subset (mem a (by simp [Prim.points])) (mem b (by simp [Prim.points]))
  | cubic c =>
    exact Cubic.curve_subset (c := c.map toR) (convex_Icc _ _)
      (mem c.p0 (by simp [Prim.points])) (mem c.p1 (by simp [Prim.points]))
      (mem c.p2 (by simp [Prim.points])) (mem c.p3 (by simp [Prim.points]))

/-- Clipping may discard geometry, but never introduces new points. -/
theorem Prim.clip_support_subset {p q : Prim} {h : Half} (e : p.clip h = some q) :
    q.support ⊆ p.support := by
  cases p with
  | cubic c => simp only [clip] at e; split at e <;> simp_all
  | seg a b =>
    cases ha : h.mem a <;> cases hb : h.mem b <;> simp [clip, ha, hb] at e
    all_goals try subst q; exact Subset.rfl
    all_goals
      obtain ⟨_,rfl⟩ := e
      simp [Half.mem] at ha hb
      apply (convex_segment (toR a) (toR b)).segment_subset
      · first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _
      refine toR_mem_segment_of_param (t := (h.w - h.val a) / (h.val b - h.val a)) ?_ ?_ rfl
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · apply (div_le_iff_of_neg (by linarith : h.val b - h.val a < 0)).mpr; linarith
    · exact div_nonneg (by linarith) (by linarith)
    · apply (div_le_iff₀ (by linarith : 0 < h.val b - h.val a)).mpr; linarith
end Ink
