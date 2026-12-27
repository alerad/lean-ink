import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The symmetries of the square

Story: `Ink`.

* `d4Act`, `IsSquare`, `d4Act_mul`, `squareAction`: an action of `DihedralGroup 4` from a quarter
  turn `R` and a mirror `M` with `R⁴ = 1`, `M² = 1`, `M R M = R³`; `r i` acts as `Rⁱ`, `sr i` as
  `M Rⁱ` (so `sr 0` is the mirror, `sr 2` the flip, `r 2` the half turn).
* `card_orbit_dvd`: every orbit of the square has `1, 2, 4` or `8` elements.
* `Pos`, `posAction` (scoped): pixel positions `Fin n × Fin n`.
* `mirror`, `transpose`, `quarter`, `canvasAction` (scoped): the canvas `[0,1]²`, turned about
  `(1/2, 1/2)`.
-/

namespace Ink

open DihedralGroup

local notation "D4" => DihedralGroup 4

/-! ## Actions from a quarter turn and a mirror -/

section Generic

variable {X : Type*}

/-- `r i` acts as `Rⁱ`, `sr i` as `M ∘ Rⁱ`. -/
def d4Act (R M : X → X) : D4 → X → X
  | r i => R^[i.val]
  | sr i => fun x => M (R^[i.val] x)

/-- The relations of the square: `R⁴ = 1`, `M² = 1`, `M R M = R³`. -/
structure IsSquare (R M : X → X) : Prop where
  R4 : ∀ x, R (R (R (R x))) = x
  MM : ∀ x, M (M x) = x
  MRM : ∀ x, M (R (M x)) = R (R (R x))

variable {R M : X → X}

theorem IsSquare.iterate_mod (h : IsSquare R M) (k : ℕ) (x : X) : R^[k] x = R^[k % 4] x := by
  have h4 : R^[4] = id := funext fun x => by simp only [Function.iterate_succ, Function.comp_apply,
    Function.iterate_zero, id, h.R4]
  conv_lhs => rw [← Nat.mod_add_div k 4]
  rw [Function.iterate_add_apply, Function.iterate_mul, h4, Function.iterate_id, id]

theorem IsSquare.R_M (h : IsSquare R M) (x : X) : R (M x) = M (R (R (R x))) := by
  rw [← h.MRM x, h.MM]

theorem IsSquare.iterate_M (h : IsSquare R M) (k : ℕ) (x : X) :
    R^[k] (M x) = M (R^[3 * k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h.R_M, show 3 * (k + 1) = 3 + 3 * k by ring,
      Function.iterate_add_apply]
    rfl

/-- **The relations make `d4Act` an action.** -/
theorem d4Act_mul (h : IsSquare R M) (g k : D4) (x : X) :
    d4Act R M (g * k) x = d4Act R M g (d4Act R M k x) := by
  have val_add : ∀ i j : ZMod 4, (i + j).val = (i.val + j.val) % 4 := fun i j => ZMod.val_add i j
  have val_sub : ∀ i j : ZMod 4, (j - i).val = (3 * i.val + j.val) % 4 := by decide
  cases g with
  | r i => cases k with
    | r j => simp only [r_mul_r, d4Act]; rw [val_add, ← h.iterate_mod, Function.iterate_add_apply]
    | sr j =>
      simp only [r_mul_sr, d4Act]
      rw [h.iterate_M, val_sub, ← h.iterate_mod, Function.iterate_add_apply]
  | sr i => cases k with
    | r j => simp only [sr_mul_r, d4Act]; rw [val_add, ← h.iterate_mod, Function.iterate_add_apply]
    | sr j =>
      simp only [sr_mul_sr, d4Act]
      rw [h.iterate_M, h.MM, val_sub, ← h.iterate_mod, Function.iterate_add_apply]

theorem d4Act_one (x : X) : d4Act R M 1 x = x := rfl

/-- The action of the square defined by a quarter turn and a mirror. -/
abbrev squareAction (h : IsSquare R M) : MulAction D4 X where
  smul := d4Act R M
  one_smul := d4Act_one
  mul_smul := d4Act_mul h

/-- **Orbits of the square have `1, 2, 4` or `8` elements**: their size divides `8`. -/
theorem card_orbit_dvd [MulAction D4 X] (x : X) : (MulAction.orbit D4 x).ncard ∣ 8 := by
  rw [← MulAction.index_stabilizer, show 8 = Nat.card D4 by rw [DihedralGroup.nat_card]]
  exact Subgroup.index_dvd_card _

end Generic

/-! ## Positions -/

/-- Pixel positions: column (left to right) and row (bottom to top). -/
abbrev Pos (n : ℕ) := Fin n × Fin n

/-- The quarter turn of positions. -/
def Pos.R {n : ℕ} (c : Pos n) : Pos n := (c.2.rev, c.1)

/-- The mirror of positions (left ↔ right). -/
def Pos.M {n : ℕ} (c : Pos n) : Pos n := (c.1.rev, c.2)

theorem Pos.isSquare (n : ℕ) : IsSquare (Pos.R (n := n)) Pos.M :=
  ⟨fun _ => by simp [Pos.R], fun _ => by simp [Pos.M], fun _ => by simp [Pos.R, Pos.M]⟩

/-- The square acts on positions (scoped: `open scoped Ink`). -/
scoped instance posAction (n : ℕ) : MulAction D4 (Pos n) := squareAction (Pos.isSquare n)

/-! ## The canvas -/

/-- The mirror `(x, y) ↦ (1 − x, y)`. With `transpose` it generates the eight symmetries of
the square. -/
def mirror : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x => 1 - x) id

/-- The transpose `(x, y) ↦ (y, x)`. -/
def transpose : ℝ × ℝ → ℝ × ℝ := Prod.swap

/-- The quarter turn of the canvas about `(1/2, 1/2)`: `(x, y) ↦ (1 − y, x)`. -/
def quarter (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.2, p.1)

theorem quarter_eq : quarter = mirror ∘ transpose := rfl

theorem isSquare_canvas : IsSquare quarter mirror :=
  ⟨fun _ => by simp [quarter], fun _ => by simp [mirror, Prod.map],
    fun _ => by simp [quarter, mirror, Prod.map]⟩

/-- The square acts on the canvas about its centre (scoped: `open scoped Ink`). -/
scoped instance canvasAction : MulAction D4 (ℝ × ℝ) := squareAction isSquare_canvas

open scoped Ink

theorem smul_def (g : D4) (p : ℝ × ℝ) : g • p = d4Act quarter mirror g p := rfl

end Ink
