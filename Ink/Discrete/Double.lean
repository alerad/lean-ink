import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Copy-mirroring along any involution

Story: `Ink`.

Copy-mirroring a part `A` along a map `σ` overlays it with its mirror image:
`double σ A = A ∪ σ A`. Pixel images (`Ink.Discrete.Px`) and lattice ink (`Ink.Discrete.Lattice`) both copy-mirror
this way.

* `double`, `mem_double`, `mem_double_iff`: the copy-mirror and its points.
* `subset_double`, `double_mono`, `double_least`: **copy-mirroring is the least closed
  enlargement.**
* `image_double`, `double_image`, `double_double`: the copy-mirror is `σ`-closed, blind to its
  side and idempotent.
-/

namespace Ink


variable {α : Type*} [DecidableEq α] {σ : α → α}

/-- Copy-mirror: overlay a part with its mirror image. -/
protected def double (σ : α → α) (A : Finset α) : Finset α := A ∪ A.image σ

theorem mem_double {A : Finset α} {p : α} : p ∈ Ink.double σ A ↔ p ∈ A ∨ ∃ a ∈ A, σ a = p := by
  simp [Ink.double]

/-- Copy-mirroring only adds. -/
theorem subset_double (A : Finset α) : A ⊆ Ink.double σ A := Finset.subset_union_left

theorem double_mono {A B : Finset α} (h : A ⊆ B) : Ink.double σ A ⊆ Ink.double σ B :=
  Finset.union_subset_union h (Finset.image_subset_image h)

/-- **Copy-mirroring is the least `σ`-closed part containing the original.** -/
theorem double_least {A B : Finset α} (hAB : A ⊆ B) (hB : B.image σ = B) :
    Ink.double σ A ⊆ B := by
  have := double_mono (σ := σ) hAB
  rwa [show Ink.double σ B = B by rw [Ink.double, hB, Finset.union_self]] at this

section Involution

variable (hσ : Function.Involutive σ)
include hσ

theorem mem_image_inv {A : Finset α} {p : α} : p ∈ A.image σ ↔ σ p ∈ A := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, hσ a]; exact ha, fun h => ⟨σ p, h, hσ p⟩⟩

theorem mem_double_iff {A : Finset α} {p : α} : p ∈ Ink.double σ A ↔ p ∈ A ∨ σ p ∈ A := by
  rw [Ink.double, Finset.mem_union, mem_image_inv hσ]

/-- **The copy-mirror is `σ`-closed.** -/
theorem image_double (A : Finset α) : (Ink.double σ A).image σ = Ink.double σ A := by
  ext p
  rw [mem_image_inv hσ, mem_double_iff hσ, mem_double_iff hσ, hσ p]
  exact Or.comm

/-- **Copy-mirroring forgets the side it started from.** -/
theorem double_image (A : Finset α) : Ink.double σ (A.image σ) = Ink.double σ A := by
  ext p
  rw [mem_double_iff hσ, mem_double_iff hσ, mem_image_inv hσ, mem_image_inv hσ, hσ p]
  exact Or.comm

/-- Copy-mirroring twice is copy-mirroring once. -/
theorem double_double (A : Finset α) : Ink.double σ (Ink.double σ A) = Ink.double σ A := by
  ext p
  rw [mem_double_iff hσ, mem_double_iff hσ, mem_double_iff hσ, hσ p]
  tauto

end Involution

end Ink
