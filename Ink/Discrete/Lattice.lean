import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Ink.Discrete.Double

/-!
# Lattice ink: finite cell sets, reflections and splitting

Story: `Ink.Discrete.Lattice`.

`Px n` is a bounded square raster and `Term` a construction; **lattice ink** is a finite set of
inked cells `ℤ × ℤ`, freely positioned (`LatticeInk`). Mirror axes sit on half-integer lines:
the vertical axis `a` is `2x = a`, so even `a` goes through a column and odd `a` between two.

**Convention.** Lattice ink is read *as written*: a picture is parsed row by row from the top,
so `y` grows **downwards** (`parse`). The canvas of `Ink` grows upwards; `upPt` is the bridge,
and under it the quarter turn `rot` of lattice ink is the *clockwise* quarter turn of the canvas
(`upPt_rot`).

* `parse`, `minX`, `minY`, `maxX`, `maxY`, `norm`: pictures, extent, and placement in the corner.
* `reflV`, `reflH`, `rot`, `mirrorV`, `mirrorH`, `rotate`, `doubleV`, `doubleH`, `splitL`,
  `splitR`, `splitT`, `splitB`, `onAxisV`, `onAxisH`, `strictL`, `strictR`: mirror, turn,
  copy-mirror and split across any axis.
* `doubleV_eq_double`: copy-mirroring across `2x = a` is `Ink.double (reflV a)`, so
  the generic laws apply.
* `doubleV_symm`, `doubleV_idem`, `doubleV_of_symm`, `doubleV_mirrorV`, `doubleV_doubleH_comm`:
  a copy-mirror is symmetric, idempotent and **forgets which half it started from**;
  perpendicular copy-mirrors commute.
* `card_doubleV`, `card_doubleV_of_oneSided`: **for a pattern on one side of the axis, doubling
  adds `|G| − (ink on the axis)` cells**: the axis with the most ink, "the longest line", is the
  doubling with the least new ink.
* `split_doubleV`, `rotate_doubleV`: splitting along the same axis undoes
  a doubling of a one-sided pattern; a quarter turn turns a vertical doubling into a horizontal one.
* `upPt`, `upPt_rot`, `upPt_reflV`, `upPt_reflH`: the bridge to the upward canvas.
-/

namespace Ink

/-- Lattice ink: a finite set of inked cells, `y` growing downwards (as written). -/
abbrev LatticeInk := Finset (ℤ × ℤ)

namespace Lattice

/-! ## Pictures -/

def parseRow (y : ℤ) : List Char → ℤ → List (ℤ × ℤ)
  | [], _ => []
  | c :: cs, x => (if c = '#' then [(x, y)] else []) ++ parseRow y cs (x + 1)

def parseAux : List String → ℤ → List (ℤ × ℤ)
  | [], _ => []
  | r :: rs, y => parseRow y r.toList 0 ++ parseAux rs (y + 1)

/-- A lattice pattern from a picture: `#` is ink. -/
def parse (rows : List String) : LatticeInk := (parseAux rows 0).toFinset

def minX (G : LatticeInk) : ℤ := (G.inf fun p => (p.1 : WithTop ℤ)).untopD 0
def minY (G : LatticeInk) : ℤ := (G.inf fun p => (p.2 : WithTop ℤ)).untopD 0
def maxX (G : LatticeInk) : ℤ := (G.sup fun p => (p.1 : WithBot ℤ)).unbotD 0
def maxY (G : LatticeInk) : ℤ := (G.sup fun p => (p.2 : WithBot ℤ)).unbotD 0

/-- Move the pattern to the top-left corner, so shapes compare up to position. -/
def norm (G : LatticeInk) : LatticeInk := G.image fun p => (p.1 - minX G, p.2 - minY G)

/-! ## Operations -/

def reflV (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (a - p.1, p.2)
def reflH (b : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1, b - p.2)
/-- Quarter turn. -/
def rot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

def mirrorV (a : ℤ) (G : LatticeInk) : LatticeInk := G.image (reflV a)
def mirrorH (b : ℤ) (G : LatticeInk) : LatticeInk := G.image (reflH b)

def _root_.Ink.LatticeInk.reflectVertical (G : LatticeInk) (a : ℤ) := mirrorV a G
def _root_.Ink.LatticeInk.reflectHorizontal (G : LatticeInk) (b : ℤ) := mirrorH b G
def rotate (G : LatticeInk) : LatticeInk := G.image rot

/-- Copy-mirror across the vertical axis `2x = a`. -/
def doubleV (a : ℤ) (G : LatticeInk) : LatticeInk := G ∪ mirrorV a G
/-- Copy-mirror across the horizontal axis `2y = b`. -/
def doubleH (b : ℤ) (G : LatticeInk) : LatticeInk := G ∪ mirrorH b G

def splitL (a : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => 2 * p.1 ≤ a
def splitR (a : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => a ≤ 2 * p.1
def splitT (b : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => 2 * p.2 ≤ b
def splitB (b : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => b ≤ 2 * p.2

/-- Ink lying on the vertical axis `2x = a`. -/
def onAxisV (a : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => 2 * p.1 = a
def onAxisH (b : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => 2 * p.2 = b

/-! ## General theorems -/

@[simp] theorem reflV_reflV (a : ℤ) (p : ℤ × ℤ) : reflV a (reflV a p) = p := by
  simp [reflV]

@[simp] theorem reflH_reflH (b : ℤ) (p : ℤ × ℤ) : reflH b (reflH b p) = p := by
  simp [reflH]

theorem reflV_injective (a : ℤ) : Function.Injective (reflV a) :=
  Function.LeftInverse.injective (reflV_reflV a)

theorem reflH_injective (b : ℤ) : Function.Injective (reflH b) :=
  Function.LeftInverse.injective (reflH_reflH b)

@[simp] theorem mirrorV_mirrorV (a : ℤ) (G : LatticeInk) : mirrorV a (mirrorV a G) = G := by
  simp [mirrorV, Finset.image_image, Function.comp_def]

@[simp] theorem mirrorH_mirrorH (b : ℤ) (G : LatticeInk) : mirrorH b (mirrorH b G) = G := by
  simp [mirrorH, Finset.image_image, Function.comp_def]

theorem mirrorV_union (a : ℤ) (G H : LatticeInk) : mirrorV a (G ∪ H) = mirrorV a G ∪ mirrorV a H := by
  simp [mirrorV, Finset.image_union]

theorem mirrorH_union (b : ℤ) (G H : LatticeInk) : mirrorH b (G ∪ H) = mirrorH b G ∪ mirrorH b H := by
  simp [mirrorH, Finset.image_union]

/-- A doubled pattern is symmetric about its axis. -/
theorem doubleV_symm (a : ℤ) (G : LatticeInk) : mirrorV a (doubleV a G) = doubleV a G :=
  image_double (reflV_reflV a) G

theorem doubleH_symm (b : ℤ) (G : LatticeInk) : mirrorH b (doubleH b G) = doubleH b G :=
  image_double (reflH_reflH b) G

/-- Doubling twice across the same axis is doubling once. -/
theorem doubleV_idem (a : ℤ) (G : LatticeInk) : doubleV a (doubleV a G) = doubleV a G :=
  double_double (reflV_reflV a) G

theorem doubleH_idem (b : ℤ) (G : LatticeInk) : doubleH b (doubleH b G) = doubleH b G :=
  double_double (reflH_reflH b) G

/-- A pattern that is already symmetric is a fixed point of doubling. -/
theorem doubleV_of_symm (a : ℤ) (G : LatticeInk) (h : mirrorV a G = G) : doubleV a G = G := by
  rw [doubleV, h, Finset.union_self]

/-- **Doubling forgets which half it started from.** -/
theorem doubleV_mirrorV (a : ℤ) (G : LatticeInk) : doubleV a (mirrorV a G) = doubleV a G :=
  double_image (reflV_reflV a) G

theorem mirrorV_mirrorH_comm (a b : ℤ) (G : LatticeInk) :
    mirrorV a (mirrorH b G) = mirrorH b (mirrorV a G) := by
  simp only [mirrorV, mirrorH, Finset.image_image]
  congr 1

/-- **Perpendicular doublings commute.** -/
theorem doubleV_doubleH_comm (a b : ℤ) (G : LatticeInk) :
    doubleV a (doubleH b G) = doubleH b (doubleV a G) := by
  simp only [doubleV, doubleH, mirrorV_union, mirrorH_union, mirrorV_mirrorH_comm]
  ext p; simp only [Finset.mem_union]; tauto

/-- New ink: `|double| + |G ∩ mirror| = 2|G|`. -/
theorem card_doubleV (a : ℤ) (G : LatticeInk) :
    (doubleV a G).card + (G ∩ mirrorV a G).card = 2 * G.card := by
  rw [doubleV, Finset.card_union_add_card_inter, mirrorV,
    Finset.card_image_of_injective _ (reflV_injective a), two_mul]

/-- The pattern lies on the left of the axis. -/
def OneSidedV (a : ℤ) (G : LatticeInk) : Prop := ∀ p ∈ G, 2 * p.1 ≤ a

theorem inter_mirrorV_of_oneSided (a : ℤ) (G : LatticeInk) (hG : OneSidedV a G) :
    G ∩ mirrorV a G = onAxisV a G := by
  ext p
  simp only [Finset.mem_inter, mirrorV, Finset.mem_image, onAxisV, Finset.mem_filter]
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    have h1 := hG _ hp; have h2 := hG q hq
    simp only [reflV] at h1 ⊢
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hax⟩
    refine ⟨hp, p, hp, ?_⟩
    simp only [reflV]; ext <;> simp; omega

/-- **For a pattern on one side of the axis, doubling adds `|G| − (ink on the
axis)` new cells.** So choosing the axis with the most ink on it, "the longest
line", is choosing the doubling with the least new ink. -/
theorem card_doubleV_of_oneSided (a : ℤ) (G : LatticeInk) (hG : OneSidedV a G) :
    (doubleV a G).card + (onAxisV a G).card = 2 * G.card := by
  rw [← inter_mirrorV_of_oneSided a G hG, card_doubleV]

/-- **Split undoes double along the same axis**, for a pattern on one side of
it: the two halves are exactly the pattern and its mirror image. -/
theorem split_doubleV (a : ℤ) (G : LatticeInk) (hG : OneSidedV a G) :
    splitL a (doubleV a G) = G ∧ splitR a (doubleV a G) = mirrorV a G := by
  constructor
  · ext p
    simp only [splitL, doubleV, mirrorV, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hp | ⟨q, hq, rfl⟩, hx⟩
      · exact hp
      · have := hG q hq
        simp only [reflV] at hx ⊢
        have hq1 : q.1 = a - q.1 := by omega
        convert hq using 1; ext <;> simp; omega
    · intro hp; exact ⟨Or.inl hp, hG p hp⟩
  · ext p
    simp only [splitR, doubleV, mirrorV, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hp | ⟨q, hq, rfl⟩, hx⟩
      · have := hG p hp
        refine ⟨p, hp, ?_⟩
        simp only [reflV]; ext <;> simp; omega
      · exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Or.inr ⟨q, hq, rfl⟩, ?_⟩
      have := hG q hq; simp only [reflV]; omega

/-- **A quarter turn turns a vertical doubling into a horizontal one**, about
the same line number: the axis must travel with the pattern. -/
theorem rotate_doubleV (a : ℤ) (G : LatticeInk) : rotate (doubleV a G) = doubleH a (rotate G) := by
  simp only [rotate, doubleV, doubleH, mirrorV, mirrorH, Finset.image_union, Finset.image_image]
  congr 2

/-! ## Halves without the axis, and axis facts -/

variable {a : ℤ} {G : LatticeInk}

/-- Cells strictly left of the axis. -/
def strictL (a : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => 2 * p.1 < a
/-- Cells strictly right of the axis. -/
def strictR (a : ℤ) (G : LatticeInk) : LatticeInk := G.filter fun p => a < 2 * p.1

theorem mem_mirrorV {q : ℤ × ℤ} : q ∈ mirrorV a G ↔ reflV a q ∈ G := by
  simp only [mirrorV, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro h; exact ⟨_, h, reflV_reflV a q⟩

theorem reflV_mem (hG : mirrorV a G = G) {p : ℤ × ℤ} (hp : p ∈ G) : reflV a p ∈ G := by
  rw [← mem_mirrorV, hG]; exact hp

theorem not_on_axis (hax : onAxisV a G = ∅) {p : ℤ × ℤ} (hp : p ∈ G) : 2 * p.1 ≠ a := by
  have := Finset.filter_eq_empty_iff.mp hax hp
  exact this


/-- Copy-mirroring across `2x = a` is the generic copy-mirror along `reflV a`. -/
theorem doubleV_eq_double (a : ℤ) (G : LatticeInk) :
    doubleV a G = Ink.double (reflV a) G := rfl

theorem doubleH_eq_double (b : ℤ) (G : LatticeInk) :
    doubleH b G = Ink.double (reflH b) G := rfl

/-! ## The bridge to the upward canvas -/

/-- A cell as written (`y` down) on the upward canvas. -/
def upPt (p : ℤ × ℤ) : ℤ × ℤ := (p.1, -p.2)

/-- **Turning lattice ink is the clockwise quarter turn of the upward canvas.** -/
theorem upPt_rot (p : ℤ × ℤ) : upPt (rot p) = ((upPt p).2, -(upPt p).1) := by
  simp [upPt, rot]

theorem upPt_reflV (a : ℤ) (p : ℤ × ℤ) : upPt (reflV a p) = (a - (upPt p).1, (upPt p).2) := by
  simp [upPt, reflV]

theorem upPt_reflH (b : ℤ) (p : ℤ × ℤ) : upPt (reflH b p) = ((upPt p).1, -b - (upPt p).2) := by
  simp [upPt, reflH]; ring

end Lattice

end Ink
