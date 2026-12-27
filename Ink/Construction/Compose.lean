import Mathlib.Analysis.Convex.Between
import Ink.Core.Box
import Ink.Construction.Basic

/-!
# Composing drawings: pivot mirrors, cuts, and deciding that two drawings agree

Story: `Ink`.

* `Term.ofPrims`, `Term.ofList`, `Term.bbox`: a list of primitives or drawings as one drawing;
  the bounding box of the control points, which contains the drawing.
* `Term.mirrorCopyX`, `Term.mirrorCopyY`: copy a drawing across any vertical or horizontal pivot
  line and overlay the copy.
* `Half`, `Prim.clip`, `Term.cut`, `Term.cutLeft`, `Term.cutRight`, `Term.cutBelow`,
  `Term.cutAbove`: keep the part of a drawing in a half-plane. Segment crossings are rational
  (an isolated surviving endpoint is dropped); a curve is kept when its control points lie in the half-plane
  (then so does the curve) and dropped otherwise, so cuts are meant along lines that curves only
  touch.
* `Term.straighten`, `Term.onlyLines`: replace each curve by its chord, or drop the curves.
* `onSeg`, `toR_mem_segment`, `segment_subset_union`: exact tests that a rational point lies on a
  segment, and splitting a segment at a point on it.
* `Term.drawsWithin`, `Term.drawsSame`, `Term.support_subset_of_drawsWithin`,
  `Term.support_eq_of_drawsSame`: **decidable checks that one drawing draws only points of
  another, and that two drawings draw the same points**. A segment may be covered by several
  collinear pieces (it is split at their ends); a curve must appear in the other drawing, in either
  direction. Both checks are sound but incomplete, so `decide` proves equalities of drawn point sets.
-/

namespace Ink

open Set

/-! ## Building and moving -/

/-- A primitive as a drawing. -/
def Prim.toTerm : Prim → Term
  | .seg a b => .seg a b
  | .cubic c => .cubic c

/-- A list of primitives as a drawing: their overlay. -/
def Term.ofPrims : List Prim → Term
  | [] => .empty
  | [p] => p.toTerm
  | p :: ps => .overlay p.toTerm (ofPrims ps)

theorem Term.prims_ofPrims : ∀ ps : List Prim, (Term.ofPrims ps).prims = ps
  | [] => rfl
  | [p] => by cases p <;> rfl
  | p :: q :: ps => by
    show (Term.overlay p.toTerm (Term.ofPrims (q :: ps))).prims = _
    rw [Term.prims, prims_ofPrims (q :: ps)]
    cases p <;> rfl

/-- A list of drawings as one drawing: their overlay. -/
def Term.ofList : List Term → Term
  | [] => .empty
  | [t] => t
  | t :: ts => .overlay t (ofList ts)

/-- The control points of a primitive. -/
def Prim.points : Prim → List (ℚ × ℚ)
  | .seg a b => [a, b]
  | .cubic c => [c.p0, c.p1, c.p2, c.p3]

/-- The bounding box of all control points (which contains the drawing), if any. -/
def Term.bbox (t : Term) : Option (ℚ × ℚ × ℚ × ℚ) :=
  (Box2.ofPoints (t.prims.flatMap Prim.points)).map fun b => (b.minX,b.minY,b.maxX,b.maxY)

def Term.reflectVertical (t : Term) (x : ℚ := 0) := Term.map (Affine2.reflectVertical x) t
def Term.reflectHorizontal (t : Term) (y : ℚ := 0) := Term.map (Affine2.reflectHorizontal y) t

/-- Copy a drawing across the vertical pivot line `x = a` and overlay the copy. -/
def Term.mirrorCopyX (a : ℚ) (t : Term) : Term := .overlay t (t.reflectVertical a)

/-- Copy a drawing across the horizontal pivot line `y = b` and overlay the copy. -/
def Term.mirrorCopyY (b : ℚ) (t : Term) : Term := .overlay t (t.reflectHorizontal b)

/-! ## Cuts -/

/-- The half-plane `u x + v y ≤ w`. -/
structure Half where
  u : ℚ
  v : ℚ
  w : ℚ
  deriving DecidableEq, Repr

namespace Half

/-- `u x + v y` at a point. -/
def val (h : Half) (p : ℚ × ℚ) : ℚ := h.u * p.1 + h.v * p.2

/-- The point lies in the half-plane. -/
def mem (h : Half) (p : ℚ × ℚ) : Bool := decide (h.val p ≤ h.w)

/-- `x ≤ a`. -/
def left (a : ℚ) : Half := ⟨1, 0, a⟩
/-- `x ≥ a`. -/
def right (a : ℚ) : Half := ⟨-1, 0, -a⟩
/-- `y ≤ b`. -/
def below (b : ℚ) : Half := ⟨0, 1, b⟩
/-- `y ≥ b`. -/
def above (b : ℚ) : Half := ⟨0, -1, -b⟩

end Half

/-- The part of a primitive in a half-plane, if any. A segment is clipped at its crossing with
the boundary (a single point left over is dropped); a curve is kept whole when its control
points lie in the half-plane and dropped otherwise. -/
def Prim.clip (h : Half) : Prim → Option Prim
  | .seg a b =>
    match h.mem a, h.mem b with
    | true, true => some (.seg a b)
    | false, false => none
    | ma, _ =>
      let t := (h.w - h.val a) / (h.val b - h.val a)
      let m : ℚ × ℚ := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
      let keep := if ma then a else b
      if m = keep then none else some (.seg keep m)
  | .cubic c => if [c.p0, c.p1, c.p2, c.p3].all h.mem then some (.cubic c) else none

/-- The part of a drawing in a half-plane. -/
def Term.cut (h : Half) (t : Term) : Term := .ofPrims (t.prims.filterMap (Prim.clip h))

/-- The part with `x ≤ a`. -/
def Term.cutLeft (a : ℚ) : Term → Term := Term.cut (.left a)
/-- The part with `x ≥ a`. -/
def Term.cutRight (a : ℚ) : Term → Term := Term.cut (.right a)
/-- The part with `y ≤ b`. -/
def Term.cutBelow (b : ℚ) : Term → Term := Term.cut (.below b)
/-- The part with `y ≥ b`. -/
def Term.cutAbove (b : ℚ) : Term → Term := Term.cut (.above b)

/-- Replace each curve by its chord. -/
def Term.straighten (t : Term) : Term :=
  .ofPrims (t.prims.map fun
    | .seg a b => .seg a b
    | .cubic c => .seg c.p0 c.p3)

/-- Drop the curves, keeping the straight strokes. -/
def Term.onlyLines (t : Term) : Term :=
  .ofPrims (t.prims.filter fun | .seg _ _ => true | .cubic _ => false)

/-! ## Points on segments -/

/-- `q` lies on the segment `a b` (exact rational test). -/
def onSeg (a b q : ℚ × ℚ) : Bool :=
  if a = b then decide (q = a) else
    let t := ((q.1 - a.1) * (b.1 - a.1) + (q.2 - a.2) * (b.2 - a.2)) /
      ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)
    decide (0 ≤ t) && decide (t ≤ 1) &&
      decide (q = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)))

theorem toR_mem_segment_of_param {a b q : ℚ × ℚ} {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hq : q = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))) :
    toR q ∈ segment ℝ (toR a) (toR b) := by
  subst hq
  refine ⟨1 - (t : ℝ), t, ?_, by exact_mod_cast h0, by ring, ?_⟩
  · have : (t : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  · ext <;> simp [toR] <;> ring

/-- **The test is sound.** -/
theorem toR_mem_segment {a b q : ℚ × ℚ} (h : onSeg a b q = true) :
    toR q ∈ segment ℝ (toR a) (toR b) := by
  unfold onSeg at h
  split_ifs at h with hab
  · rw [of_decide_eq_true h]
    exact left_mem_segment ℝ _ _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact toR_mem_segment_of_param h.1.1 h.1.2 h.2

/-- **A segment is covered by its two parts at any point on it.** -/
theorem segment_subset_union {a b m : ℝ × ℝ} (hm : m ∈ segment ℝ a b) :
    segment ℝ a b ⊆ segment ℝ a m ∪ segment ℝ m b := by
  intro x hx
  rw [mem_segment_iff_wbtw] at hm hx
  rw [mem_union, mem_segment_iff_wbtw, mem_segment_iff_wbtw]
  obtain ⟨t, ht, rfl⟩ := hm
  obtain ⟨s, hs, rfl⟩ := hx
  rcases wbtw_or_wbtw_smul_vadd_of_nonneg a (b -ᵥ a) hs.1 ht.1 with h | h
  · left
    simpa only [AffineMap.lineMap_apply] using h
  · right
    have hab : Wbtw ℝ a (AffineMap.lineMap a b s) b := ⟨s, hs, rfl⟩
    exact hab.trans_left_right (by simpa only [AffineMap.lineMap_apply] using h)

/-! ## Deciding that drawings agree -/

/-- The primitive `p` lies inside the primitive `q`: a segment inside a segment, or the same
curve in either direction. -/
def Prim.within : Prim → Prim → Bool
  | .seg c d, .seg a b => onSeg a b c && onSeg a b d
  | .cubic c, .cubic d => (Prim.cubic c).sameAs (.cubic d)
  | _, _ => false

theorem Prim.support_subset_of_within {p q : Prim} (h : p.within q = true) :
    p.support ⊆ q.support := by
  cases p with
  | seg c d => cases q with
    | seg a b =>
      simp only [Prim.within, Bool.and_eq_true] at h
      exact (convex_segment _ _).segment_subset (toR_mem_segment h.1) (toR_mem_segment h.2)
    | cubic => simp [Prim.within] at h
  | cubic c => cases q with
    | seg => simp [Prim.within] at h
    | cubic d =>
      exact (Prim.support_of_sameAs (show (Prim.cubic c).sameAs (.cubic d) = true from h)).subset

/-- The end points of a primitive. -/
def Prim.ends : Prim → List (ℚ × ℚ)
  | .seg a b => [a, b]
  | .cubic c => [c.p0, c.p3]

/-- An end point of some primitive of `P` lying strictly inside the segment `a b`. -/
def splitPoint (P : List Prim) (a b : ℚ × ℚ) : Option (ℚ × ℚ) :=
  (P.flatMap Prim.ends).find? fun m => onSeg a b m && m != a && m != b

theorem onSeg_of_splitPoint {P : List Prim} {a b m : ℚ × ℚ} (h : splitPoint P a b = some m) :
    onSeg a b m = true := by
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  exact this.1.1

/-- The segment `a b` is covered by primitives of `P`, splitting it at their end points at most
`fuel` deep. -/
def coversSeg (P : List Prim) : ℕ → ℚ × ℚ → ℚ × ℚ → Bool
  | 0, a, b => P.any fun q => (Prim.seg a b).within q
  | n + 1, a, b => (P.any fun q => (Prim.seg a b).within q) ||
    match splitPoint P a b with
    | some m => coversSeg P n a m && coversSeg P n m b
    | none => false

theorem any_within_subset {P : List Prim} {p : Prim} (h : (P.any fun q => p.within q) = true) :
    p.support ⊆ ⋃ q ∈ P, q.support := by
  obtain ⟨q, hq, hw⟩ := List.any_eq_true.1 h
  exact (Prim.support_subset_of_within hw).trans (subset_biUnion_of_mem hq)

/-- **Covering is sound.** -/
theorem segment_subset_of_coversSeg {P : List Prim} :
    ∀ {n : ℕ} {a b : ℚ × ℚ}, coversSeg P n a b = true →
      segment ℝ (toR a) (toR b) ⊆ ⋃ q ∈ P, q.support
  | 0, a, b, h => any_within_subset (p := .seg a b) h
  | n + 1, a, b, h => by
    simp only [coversSeg, Bool.or_eq_true] at h
    rcases h with h | h
    · exact any_within_subset (p := .seg a b) h
    · split at h
      · rename_i m hm
        simp only [Bool.and_eq_true] at h
        exact (segment_subset_union (toR_mem_segment (onSeg_of_splitPoint hm))).trans
          (union_subset (segment_subset_of_coversSeg h.1) (segment_subset_of_coversSeg h.2))
      · simp at h

/-- The primitive is covered by the primitives of `P`. -/
def Prim.coveredIn (P : List Prim) : Prim → Bool
  | .seg a b => coversSeg P (2 * P.length + 2) a b
  | p => P.any fun q => p.within q

theorem Prim.support_subset_of_coveredIn {P : List Prim} {p : Prim}
    (h : p.coveredIn P = true) : p.support ⊆ ⋃ q ∈ P, q.support := by
  cases p with
  | seg a b => exact segment_subset_of_coversSeg h
  | cubic c => exact any_within_subset h

/-- Every point `t` draws is drawn by `t'` (decidable). -/
def Term.drawsWithin (t t' : Term) : Bool := t.prims.all (Prim.coveredIn t'.prims)

/-- `t` and `t'` draw the same points (decidable). -/
def Term.drawsSame (t t' : Term) : Bool := t.drawsWithin t' && t'.drawsWithin t

theorem Term.support_subset_of_drawsWithin {t t' : Term} (h : t.drawsWithin t' = true) :
    t.support ⊆ t'.support := by
  rw [support_eq_prims t, support_eq_prims t']
  exact iUnion₂_subset fun p hp =>
    Prim.support_subset_of_coveredIn (List.all_eq_true.1 h p hp)

/-- **Two drawings that `drawsSame` accepts draw the same points.** -/
theorem Term.support_eq_of_drawsSame {t t' : Term} (h : t.drawsSame t' = true) :
    t.support = t'.support := by
  simp only [drawsSame, Bool.and_eq_true] at h
  exact (support_subset_of_drawsWithin h.1).antisymm (support_subset_of_drawsWithin h.2)

end Ink
