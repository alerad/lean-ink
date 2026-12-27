import Ink.Core.Viewport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Ink.Rect
theorem inset_subset (r : Rect ℚ) (i : Insets) (p : ℚ × ℚ)
    (hl : 0 ≤ i.left) (hr : 0 ≤ i.right) (ht : 0 ≤ i.top) (hb : 0 ≤ i.bottom)
    (h : (r.inset i).contains p) : r.contains p := by
  simp only [contains,inset,right,bottom] at *
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Disjoint interiors: shared grid edges are allowed. -/
def separated (a b : Rect ℚ) :=
  a.right ≤ b.x ∨ b.right ≤ a.x ∨ a.bottom ≤ b.y ∨ b.bottom ≤ a.y

private theorem before (x w : ℚ) (hw : 0 ≤ w) (i j : Nat) (h : i < j) :
    x + i*w + w ≤ x + j*w := by
  have hj : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hj hw]

theorem grid_pairwise_disjoint (r : Rect ℚ) (cols rows i j k l : Nat)
    (hw : 0 ≤ r.width) (hh : 0 ≤ r.height) (hne : (i,j) ≠ (k,l)) :
    (r.cell cols rows i j).separated (r.cell cols rows k l) := by
  have w := div_nonneg hw (Nat.cast_nonneg (α := ℚ) cols)
  have h := div_nonneg hh (Nat.cast_nonneg (α := ℚ) rows)
  rcases lt_trichotomy i k with a|a|a
  · exact .inl (before _ _ w _ _ a)
  · subst k
    rcases lt_trichotomy j l with b|b|b
    · exact .inr (.inr (.inl (before _ _ h _ _ b)))
    · subst l; exact False.elim (hne rfl)
    · exact .inr (.inr (.inr (before _ _ h _ _ b)))
  · exact .inr (.inl (before _ _ w _ _ a))
end Ink.Rect
