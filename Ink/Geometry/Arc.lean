import Ink.Geometry.Plane

namespace Ink

inductive Direction
  | clockwise
  | counterclockwise
  deriving DecidableEq, Repr

def Direction.reverse : Direction → Direction
  | .clockwise => .counterclockwise
  | .counterclockwise => .clockwise

@[simp] theorem Direction.reverse_reverse (d : Direction) : d.reverse.reverse = d := by
  cases d <;> rfl

structure CircularArc (K : Type*) where
  circle : Circle K
  start : Point K
  finish : Point K
  direction : Direction
  deriving DecidableEq, Repr

variable {K L : Type*}

def CircularArc.map (f : K → L) (a : CircularArc K) : CircularArc L :=
  ⟨a.circle.map f,a.start.map f,a.finish.map f,a.direction⟩

def CircularArc.reverse (a : CircularArc K) : CircularArc K :=
  ⟨a.circle,a.finish,a.start,a.direction.reverse⟩

def CircularArc.complement (a : CircularArc K) : CircularArc K :=
  {a with direction := a.direction.reverse}

variable [Field K]
def Line.locus (l : Line K) := {p | l.On p}
def Circle.locus (c : Circle K) := {p | c.On p}

def orient (a b p : Point K) : K :=
  (b.x-a.x)*(p.y-a.y) - (b.y-a.y)*(p.x-a.x)

def CircularArc.Valid (a : CircularArc K) : Prop :=
  a.circle.On a.start ∧ a.circle.On a.finish

instance [DecidableEq K] (a : CircularArc K) : Decidable a.Valid := by
  unfold CircularArc.Valid
  infer_instance

variable [LinearOrder K]

/-- Strict sides of the directed line AB. Points on the line count as neither. -/
def SameSide (a b p q : Point K) := 0 < orient a b p * orient a b q
def OppositeSide (a b p q : Point K) := orient a b p * orient a b q < 0

def Direction.accepts (d : Direction) (z : K) : Prop :=
  match d with
  | .clockwise => 0 ≤ z
  | .counterclockwise => z ≤ 0

namespace CircularArc
variable (a : CircularArc K)

/-- A CCW stroke runs on the right of its directed chord, even for major arcs.
Coincident endpoints specify just the start, never a full turn. -/
def On (p : Point K) : Prop :=
  a.circle.On p ∧ (a.start = a.finish → p = a.start) ∧
    a.direction.accepts (orient a.start a.finish p)

instance (p : Point K) : Decidable (a.On p) := by
  unfold On Direction.accepts
  cases a.direction <;> infer_instance

def support : Set (Point K) := {p | a.On p}

theorem on_start (h : a.Valid) : a.On a.start := by
  refine ⟨h.1, fun _ => rfl, ?_⟩
  cases a.direction <;> simp [Direction.accepts, orient]

theorem on_finish (h : a.Valid) : a.On a.finish := by
  refine ⟨h.2, Eq.symm, ?_⟩
  cases a.direction <;> simp [Direction.accepts, orient, mul_comm]

theorem support_subset_circle : a.support ⊆ a.circle.locus := fun _ h => h.1

theorem reverse_support [IsStrictOrderedRing K] : a.reverse.support = a.support := by
  ext p
  have e : orient a.finish a.start p = -orient a.start a.finish p := by unfold orient; ring
  simp only [support, Set.mem_ofPred_eq, On, reverse, e]
  cases a.direction <;> simp [Direction.reverse, Direction.accepts] <;> grind

theorem complement_union (h : a.start ≠ a.finish) :
    a.support ∪ a.complement.support = a.circle.locus := by
  ext p
  simp only [support, Set.mem_union, Set.mem_ofPred_eq, On, complement, Circle.locus]
  cases a.direction <;> simp [Direction.reverse, Direction.accepts, h] <;> grind

/-- Stopping at any point on an arc cannot add points to the stroke. -/
theorem prefix_support_subset [IsStrictOrderedRing K] (h : a.Valid) {q : Point K}
    (hq : a.On q) : ({a with finish := q} : CircularArc K).support ⊆ a.support := by
  intro p hp
  by_cases he : a.start = q
  · exact (hp.2.1 he).symm ▸ a.on_start h
  have pos : 0 < dist2 a.start q := by
    unfold dist2
    by_cases hx : q.x = a.start.x
    · have hy : q.y ≠ a.start.y := fun hy => he (by ext <;> simp [hx,hy])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
  -- For points on one circle, squared chord lengths weight the two orientations.
  have e : orient a.start a.finish p * dist2 a.start q =
      orient a.start a.finish q * dist2 a.start p +
      orient a.start q p * dist2 a.start a.finish := by
    have eq (x : Point K) (hx : a.circle.On x) :
        dist2 a.start x = 2 * ((a.circle.center.x-a.start.x)*(x.x-a.start.x) +
          (a.circle.center.y-a.start.y)*(x.y-a.start.y)) := by
      have hx' := hx.trans h.1.symm
      unfold dist2 at hx' ⊢
      linear_combination hx'
    rw [eq q hq.1, eq p hp.1, eq _ h.2]
    unfold orient
    ring
  refine ⟨hp.1, fun hf => (he (hq.2.1 hf).symm).elim, ?_⟩
  have h₁ := hq.2.2
  have h₂ : a.direction.accepts (orient a.start q p) := hp.2.2
  have np : 0 ≤ dist2 a.start p := by unfold dist2; positivity
  have nf : 0 ≤ dist2 a.start a.finish := by unfold dist2; positivity
  cases hd : a.direction <;> simp only [hd, Direction.accepts] at h₁ h₂ ⊢
  · apply nonneg_of_mul_nonneg_left _ pos
    rw [e]
    exact add_nonneg (mul_nonneg h₁ np) (mul_nonneg h₂ nf)
  · apply nonpos_of_mul_nonpos_left _ pos
    rw [e]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₁ np) (mul_nonpos_of_nonpos_of_nonneg h₂ nf)

end CircularArc
end Ink
