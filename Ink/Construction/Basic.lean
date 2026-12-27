import Ink.Geometry.Affine

/-!
# Constructions: drawings with a history

Story: `Ink`.

* `Prim`, `Prim.support`, `Prim.act`, `Prim.support_act`, `Prim.map`, `Prim.support_map`:
  rational segments and cubics, moved exactly by the square and by any exact affine map.
* `Term` (`empty`, `seg`, `cubic`, `named`, `act`, `overlay`, `mirrorCopy`, `map`), `Term.support`,
  `Term.prims`, `Term.support_eq_prims`: a construction keeps its history as data; its support is
  the set of points it draws, and it flattens to finitely many primitives.
* `Term.undo`, `Term.support_of_undo`: undoing the last overlay or mirror-copy recovers the
  recorded operands, which draw the whole support between them.
* `Term.support_mirrorCopy_fixed`: a mirror-copy by an involution is fixed by it.
* `undo_not_descends_of`, `dot`, `undo_not_descends`: two constructions can draw the same points
  yet undo to different parts, so **undoing does not descend to the drawn points**. (Two dots in
  either order suffice.)
* `polyline`, `Prim.sameAs`, `Term.coveredBy`, `Term.support_eq_of_coveredBy`, `Term.inCanvas`:
  pen-order strokes, and decidable checks that two constructions draw the same points.
-/

namespace Ink

open DihedralGroup Set
open scoped Ink

local notation "D4" => DihedralGroup 4

/-! ## Primitives -/

/-- A drawing primitive with rational control points. -/
inductive Prim
  | seg (a b : ℚ × ℚ)
  | cubic (c : Cubic (ℚ × ℚ))
  deriving DecidableEq, Repr

/-- The points a primitive draws. -/
noncomputable def Prim.support : Prim → Set (ℝ × ℝ)
  | .seg a b => segment ℝ (toR a) (toR b)
  | .cubic c => (c.map toR).curve

/-- Move a primitive by an exact affine map (computable). -/
def Prim.map (m : Affine2 ℚ) : Prim → Prim
  | .seg a b => .seg (m.apply a) (m.apply b)
  | .cubic c => .cubic (c.map m.apply)

/-- **An affine map moves exactly what a primitive draws.** -/
theorem Prim.support_map (m : Affine2 ℚ) (p : Prim) :
    (p.map m).support = m.toAff '' p.support := by
  cases p with
  | seg a b => simp only [Prim.map, Prim.support, Affine2.toR_apply, image_segment]
  | cubic c =>
    simp only [Prim.map, Prim.support]
    rw [Cubic.image_curve, Cubic.map_map, Cubic.map_map]
    congr 2
    funext x
    exact Affine2.toR_apply m x

def Prim.act (g : D4) := Prim.map (Affine2.ofD4 g)

theorem Prim.support_act (g : D4) (p : Prim) :
    (p.act g).support = (fun x => g • x) '' p.support := by
  rw [Prim.act, Prim.support_map, show ⇑(Affine2.ofD4 g).toAff = _ from funext (Affine2.ofD4_real g)]

/-! ## Constructions -/

/-- A construction: its history is data. -/
inductive Term
  | empty
  | seg (a b : ℚ × ℚ)
  | cubic (c : Cubic (ℚ × ℚ))
  | named (name : String) (t : Term)
  | act (g : D4) (t : Term)
  | overlay (s t : Term)
  | mirrorCopy (g : D4) (t : Term)
  | map (m : Affine2 ℚ) (t : Term)
  deriving DecidableEq

namespace Term

/-- The points a construction draws. -/
noncomputable def support : Term → Set (ℝ × ℝ)
  | empty => ∅
  | seg a b => segment ℝ (toR a) (toR b)
  | cubic c => (c.map toR).curve
  | named _ t => t.support
  | act g t => (fun x => g • x) '' t.support
  | overlay s t => s.support ∪ t.support
  | mirrorCopy g t => t.support ∪ (fun x => g • x) '' t.support
  | map m t => m.toAff '' t.support

/-- The primitives a construction draws (computable). -/
def prims : Term → List Prim
  | empty => []
  | seg a b => [.seg a b]
  | cubic c => [.cubic c]
  | named _ t => t.prims
  | act g t => t.prims.map (Prim.act g)
  | overlay s t => s.prims ++ t.prims
  | mirrorCopy g t => t.prims ++ t.prims.map (Prim.act g)
  | map m t => t.prims.map (Prim.map m)

theorem biUnion_append (l₁ l₂ : List Prim) :
    ⋃ p ∈ l₁ ++ l₂, p.support = (⋃ p ∈ l₁, p.support) ∪ ⋃ p ∈ l₂, p.support := by
  ext x
  simp only [mem_iUnion, mem_union, List.mem_append, exists_prop]
  constructor
  · rintro ⟨p, hp | hp, hx⟩
    exacts [Or.inl ⟨p, hp, hx⟩, Or.inr ⟨p, hp, hx⟩]
  · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
    exacts [⟨p, Or.inl hp, hx⟩, ⟨p, Or.inr hp, hx⟩]

private theorem support_map_list (m : Affine2 ℚ) (l : List Prim) :
    ⋃ p ∈ l.map (Prim.map m), p.support = m.toAff '' ⋃ p ∈ l, p.support := by
  rw [image_iUnion₂]
  ext x
  simp [Prim.support_map]

/-- **A construction draws exactly the points of its primitives.** -/
theorem support_eq_prims (t : Term) : t.support = ⋃ p ∈ t.prims, p.support := by
  induction t with
  | empty => simp [support, prims]
  | seg a b => simp [support, prims, Prim.support]
  | cubic c => simp [support, prims, Prim.support]
  | named _ t ih => exact ih
  | act g t ih => rw [support, prims, Prim.act, support_map_list, ih, show ⇑(Affine2.ofD4 g).toAff = _ from funext (Affine2.ofD4_real g)]
  | overlay s t ihs iht => rw [support, prims, biUnion_append, ihs, iht]
  | mirrorCopy g t ih => rw [support, prims, biUnion_append, Prim.act, support_map_list, ih, show ⇑(Affine2.ofD4 g).toAff = _ from funext (Affine2.ofD4_real g)]
  | map m t ih => rw [support, prims, support_map_list, ih]

/-- Undo the last overlay or mirror-copy: the recorded operands. -/
def undo : Term → Option (Term × Term)
  | named _ t => t.undo
  | overlay s t => some (s, t)
  | mirrorCopy g t => some (t, act g t)
  | _ => none

/-- **The recorded operands draw the whole support.** -/
theorem support_of_undo {t a b : Term} (h : t.undo = some (a, b)) :
    t.support = a.support ∪ b.support := by
  induction t with
  | named _ t ih => exact ih h
  | overlay s t => cases h; rfl
  | mirrorCopy g t => cases h; rfl
  | seg => cases h
  | cubic => cases h
  | act => cases h
  | map => cases h
  | empty => cases h

/-- **A mirror-copy by an involution is fixed by it.** -/
theorem support_mirrorCopy_fixed {g : D4} (hg : g * g = 1) (t : Term) :
    (fun x => g • x) '' (mirrorCopy g t).support = (mirrorCopy g t).support := by
  simp only [support, image_union, image_image, smul_smul, hg, one_smul, image_id']
  exact union_comm _ _

end Term

/-! ## Undoing does not descend -/

/-- **Two constructions that draw the same points but undo to first parts drawing different
points show that undoing does not descend.** -/
theorem undo_not_descends_of {t t' a b a' b' : Term} (h : t.undo = some (a, b))
    (h' : t'.undo = some (a', b')) (hs : t.support = t'.support) (ha : a.support ≠ a'.support) :
    ¬ ∃ F : Set (ℝ × ℝ) → Set (ℝ × ℝ),
      ∀ t a b : Term, t.undo = some (a, b) → F t.support = a.support := by
  rintro ⟨F, hF⟩
  exact ha (by rw [← hF t a b h, ← hF t' a' b' h', hs])

/-- A dot: the segment from a point to itself. -/
protected def dot (a : ℚ × ℚ) : Term := .seg a a

theorem support_dot (a : ℚ × ℚ) : (Ink.dot a).support = {toR a} := segment_same ℝ _

/-- **Undoing does not descend to the drawn points**: two dots overlaid in either order draw the
same points, yet undo to different first parts. -/
theorem undo_not_descends :
    ¬ ∃ F : Set (ℝ × ℝ) → Set (ℝ × ℝ),
      ∀ t a b : Term, t.undo = some (a, b) → F t.support = a.support :=
  undo_not_descends_of (t := .overlay (Ink.dot (0, 0)) (Ink.dot (1, 0)))
    (t' := .overlay (Ink.dot (1, 0)) (Ink.dot (0, 0))) rfl rfl (union_comm _ _) (by
      rw [support_dot, support_dot, Ne, singleton_eq_singleton_iff]
      simp [toR])

/-! ## Polylines and comparing constructions -/

/-- A pen stroke through a list of points, in pen order. -/
def polyline : ℚ × ℚ → List (ℚ × ℚ) → Term
  | p, [] => .seg p p
  | p, [q] => .seg p q
  | p, q :: q' :: rest => .overlay (.seg p q) (polyline q (q' :: rest))

/-- Two primitives that visibly draw the same points: equal, or drawn backwards. -/
def Prim.sameAs : Prim → Prim → Bool
  | .seg a b, .seg c d => (a == c && b == d) || (a == d && b == c)
  | .cubic c, .cubic d => c == d || c == d.rev
  | _, _ => false

theorem Prim.support_of_sameAs {p q : Prim} (h : p.sameAs q = true) : p.support = q.support := by
  cases p with
  | seg a b => cases q with
    | seg c d =>
      simp only [Prim.sameAs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
    | cubic => simp [Prim.sameAs] at h
  | cubic c => cases q with
    | seg => simp [Prim.sameAs] at h
    | cubic d =>
      simp only [Prim.sameAs, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl
      · rfl
      · simp only [Prim.support]; rw [← Cubic.rev_map, Cubic.curve_rev]

/-- Every primitive of `t` is drawn by some primitive of `t'` (decidable). -/
def Term.coveredBy (t t' : Term) : Bool := t.prims.all fun p => t'.prims.any (Prim.sameAs p)

theorem Term.support_subset_of_coveredBy {t t' : Term} (h : t.coveredBy t' = true) :
    t.support ⊆ t'.support := by
  rw [support_eq_prims, support_eq_prims]
  refine iUnion₂_subset fun p hp => ?_
  obtain ⟨q, hq, hs⟩ := List.any_eq_true.1 (List.all_eq_true.1 h p hp)
  rw [Prim.support_of_sameAs hs]
  exact subset_biUnion_of_mem hq

/-- **Two constructions that cover each other draw the same points.** -/
theorem Term.support_eq_of_coveredBy {t t' : Term} (h₁ : t.coveredBy t' = true)
    (h₂ : t'.coveredBy t = true) : t.support = t'.support :=
  (support_subset_of_coveredBy h₁).antisymm (support_subset_of_coveredBy h₂)

/-- All control points lie in the canvas `[0, 1]²` (decidable). -/
def Term.inCanvas (t : Term) : Bool :=
  t.prims.all fun
    | .seg a b => [a, b].all fun q => 0 ≤ q.1 && q.1 ≤ 1 && 0 ≤ q.2 && q.2 ≤ 1
    | .cubic c => [c.p0, c.p1, c.p2, c.p3].all fun q => 0 ≤ q.1 && q.1 ≤ 1 && 0 ≤ q.2 && q.2 ≤ 1

end Ink
