import Ink.Geometry.Plane
import Mathlib.Tactic.FieldSimp

namespace Ink
variable {K : Type} [Field K]

/-- Algebraic circle inversion. The domain excludes zero squared distances,
including nonzero isotropic vectors in some fields. -/
def Circle.inversePoint (c : Circle K) (p : Point K) : Point K :=
  let k := c.r2 / dist2 c.center p
  ⟨c.center.x + k*(p.x-c.center.x), c.center.y + k*(p.y-c.center.y)⟩

theorem Circle.inverse_dist2 (c : Circle K) (p : Point K) :
    dist2 c.center (c.inversePoint p) = c.r2^2 / dist2 c.center p := by
  unfold inversePoint
  generalize hd : dist2 c.center p = d
  simp only [dist2, add_sub_cancel_left, mul_pow, ← mul_add]
  unfold dist2 at hd
  rw [hd]
  by_cases h : d = 0
  · simp [h]
  · field_simp

theorem Circle.inverse_inverse (c : Circle K) (p : Point K)
    (hc : c.r2 ≠ 0) (hp : dist2 c.center p ≠ 0) :
    c.inversePoint (c.inversePoint p) = p := by
  rw [Circle.inversePoint, inverse_dist2]
  ext <;> simp only [inversePoint, add_sub_cancel_left] <;> field_simp <;> ring

variable [DecidableEq K]

def Circle.invertPoint (c : Circle K) (p : Point K) : Option (Point K) :=
  if c.r2 = 0 ∨ dist2 c.center p = 0 then none else some (c.inversePoint p)

/-- Generalized circles, represented by their supporting equations. -/
inductive GeneralizedCircle (K : Type) where
  | line (l : Line K)
  | circle (c : Circle K)
  deriving Repr, DecidableEq

def Circle.invertLine (c : Circle K) (l : Line K) : Option (GeneralizedCircle K) :=
  let o := c.center
  let d := l.c - (l.a*o.x + l.b*o.y)
  if c.r2 = 0 ∨ (l.a = 0 ∧ l.b = 0) then none
  else if d = 0 then some (.line l)
  else if (2 : K) = 0 then none
  else
    let k := c.r2 / (2*d)
    let q := (⟨o.x+k*l.a, o.y+k*l.b⟩ : Point K)
    some (.circle (Circle.through q o))

def Circle.invertCircle (c b : Circle K) : Option (GeneralizedCircle K) :=
  let o := c.center
  let d := dist2 o b.center - b.r2
  let x := b.center.x-o.x
  let y := b.center.y-o.y
  if c.r2 = 0 then none
  else if d = 0 then
    if (2 : K) = 0 ∨ (x = 0 ∧ y = 0) then none
    else some (.line ⟨2*x,2*y,c.r2 + 2*x*o.x + 2*y*o.y⟩)
  else
    let k := c.r2 / d
    some (.circle ⟨⟨o.x+k*x,o.y+k*y⟩, k^2*b.r2⟩)

end Ink
