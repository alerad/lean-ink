import Ink.Geometry.Square
import Ink.Discrete.Double

/-!
# Pixel images

Story: `Ink`.

* `Px`, `pxAction` (scoped), `smul_apply`: `n × n` pixel images, moved by the square.
* `ofRows`, `render`, `pxRepr` (scoped): images drawn and shown by rows, top first (`#eval`).
* `mirrorCopy`, `smul_sup`, `mirrorCopy_fixed`: copying an image by an involution and overlaying
  gives an image that involution fixes.
* See `Ink.Geometry.Square` for `card_orbit_dvd`: orbit sizes divide eight.
* `cells`, `mem_cells`, `cellsEquiv`, `cells_mirrorCopy`: an image is its set of inked pixels,
  and mirror-copying an image is copy-mirroring that set (`Ink.double`), so the
  generic laws of `Ink.Discrete.Double` apply to pixels.
-/

namespace Ink

open DihedralGroup
open scoped Ink

local notation "D4" => DihedralGroup 4

/-- An `n × n` pixel image: `A (x, y)`, column `x` left to right, row `y` bottom to top. -/
abbrev Px (n : ℕ) := Pos n → Bool

/-- The square moves images by moving their pixels (scoped: `open scoped Ink`). -/
scoped instance pxAction (n : ℕ) : MulAction D4 (Px n) where
  smul g A := fun p => A (g⁻¹ • p)
  one_smul A := by funext p; show A ((1 : D4)⁻¹ • p) = A p; rw [inv_one, one_smul]
  mul_smul g h A := by
    funext p; show A ((g * h)⁻¹ • p) = A (h⁻¹ • g⁻¹ • p); rw [mul_inv_rev, mul_smul]

open scoped Ink

variable {n : ℕ}

def Px.reflectVertical (A : Px n) : Px n := (sr 0 : D4) • A
def Px.reflectHorizontal (A : Px n) : Px n := (sr 2 : D4) • A

theorem smul_apply (g : D4) (A : Px n) (p : Pos n) : (g • A) p = A (g⁻¹ • p) := rfl

/-- The image drawn by rows, top row first. -/
def ofRows (m : Fin n → Fin n → Bool) : Px n := fun p => m p.2.rev p.1

/-- The image as text, top row first: `█` for ink, `·` for paper. -/
protected def render (A : Px n) : String :=
  "\n".intercalate <| (List.finRange n).map fun r =>
    String.ofList ((List.finRange n).map fun c => if A (c, r.rev) then '█' else '·')

/-- Show images as pictures (scoped: `open scoped Ink`). -/
scoped instance pxRepr : Repr (Px n) := ⟨fun A _ => .text (Ink.render A)⟩

/-! ## Mirror-copy -/

theorem smul_sup (g : D4) (A B : Px n) : g • (A ⊔ B) = g • A ⊔ g • B := rfl

/-- Copy an image by a symmetry and overlay the copy. -/
def mirrorCopy (g : D4) (A : Px n) : Px n := A ⊔ g • A

/-- **A mirror-copy is fixed by its mirror.** -/
theorem mirrorCopy_fixed {g : D4} (hg : g * g = 1) (A : Px n) :
    g • mirrorCopy g A = mirrorCopy g A := by
  rw [mirrorCopy, smul_sup, smul_smul, hg, one_smul, sup_comm]

/-! ## Images as sets of pixels -/

/-- The inked pixels of an image. -/
def cells (A : Px n) : Finset (Pos n) := Finset.univ.filter fun p => A p = true

@[simp] theorem mem_cells {A : Px n} {p : Pos n} : p ∈ cells A ↔ A p = true := by simp [cells]

/-- **An image is its set of inked pixels.** -/
def cellsEquiv : Px n ≃ Finset (Pos n) where
  toFun := cells
  invFun s p := decide (p ∈ s)
  left_inv A := funext fun p => by cases h : A p <;> simp [h]
  right_inv s := by ext p; simp

/-- **Mirror-copying an image is copy-mirroring its pixels.** -/
theorem cells_mirrorCopy {g : D4} (hg : g * g = 1) (A : Px n) :
    cells (mirrorCopy g A) = Ink.double (g • ·) (cells A) := by
  have hσ : Function.Involutive fun p : Pos n => g • p := fun p => by
    simp only [smul_smul, hg, one_smul]
  have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  ext p
  rw [Ink.mem_double_iff hσ, mem_cells, mem_cells, mem_cells]
  show (A p || (g • A) p) = true ↔ _
  rw [smul_apply, hinv, Bool.or_eq_true]

end Ink
