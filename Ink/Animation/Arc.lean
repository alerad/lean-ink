import Ink.Animation.Basic

namespace Ink.Animation
variable {K : Type} [Field K]

/-- Rotate the tangent at the start towards the chord. Intersect that line
again with the circle. This traverses major arcs too, without radicals. -/
private def vector (a : CircularArc K) (u : K) : Point K :=
  let x := a.start.x - a.circle.center.x
  let y := a.start.y - a.circle.center.y
  let w := if a.direction == .clockwise then u-1 else 1-u
  ⟨u*(a.finish.x-a.start.x)-w*y, u*(a.finish.y-a.start.y)+w*x⟩

private def step (a : CircularArc K) (u : K) : Point K :=
  let v := vector a u
  let k := u * dist2 a.start a.finish / (v.x^2+v.y^2)
  ⟨a.start.x+k*v.x,a.start.y+k*v.y⟩

def followArc (a : CircularArc K) : Animation (Point K) := fun t =>
  if t.val = 0 then a.start else if t.val = 1 then a.finish else step a t.val

def sweepArc (a : CircularArc K) : Animation (Figure K) := fun t =>
  Figure.arc {a with finish := followArc a t}

@[simp] theorem followArc_start (a : CircularArc K) :
    followArc a Time.start = a.start := by simp [followArc,Time.start]
@[simp] theorem followArc_finish (a : CircularArc K) :
    followArc a Time.finish = a.finish := by simp [followArc,Time.finish]
@[simp] theorem sweepArc_finish (a : CircularArc K) :
    sweepArc a Time.finish = draw a := by rw [sweepArc, followArc_finish]; rfl

private theorem dot (a : CircularArc K) (h : a.Valid) (u : K) :
    2*((a.start.x-a.circle.center.x)*(vector a u).x +
       (a.start.y-a.circle.center.y)*(vector a u).y) = -(u*dist2 a.start a.finish) := by
  have e := h.1.trans h.2.symm
  unfold dist2 at e
  simp only [vector, dist2]
  linear_combination -u * e

theorem followArc_on_circle (a : CircularArc K) (h : a.Valid) (t : Time) :
    a.circle.On (followArc a t) := by
  unfold followArc
  split
  · exact h.1
  split
  · exact h.2
  let u : K := t.val
  let v := vector a u
  let n := v.x^2+v.y^2
  let k := u * dist2 a.start a.finish / n
  have hk : k * (k*n-u*dist2 a.start a.finish) = 0 := by
    by_cases hn : n = 0
    · simp [k,hn]
    · rw [show k*n = u*dist2 a.start a.finish from div_mul_cancel₀ _ hn]; ring
  change dist2 a.circle.center ⟨a.start.x+k*v.x,a.start.y+k*v.y⟩ = _
  rw [← show dist2 a.circle.center a.start = _ from h.1]
  unfold dist2
  unfold n at hk
  have hd := dot a h u
  change 2*((a.start.x-a.circle.center.x)*v.x + (a.start.y-a.circle.center.y)*v.y) = _ at hd
  linear_combination k * hd + hk

/-- Incidence with the selected stroke, not merely its supporting circle. -/
theorem followArc_on [LinearOrder K] [IsStrictOrderedRing K]
    (a : CircularArc K) (h : a.Valid) (t : Time) : a.On (followArc a t) := by
  have hc := followArc_on_circle a h t
  by_cases h0 : t.val = 0
  · simpa [followArc,h0] using a.on_start h
  by_cases h1 : t.val = 1
  · simpa [followArc,h1] using a.on_finish h
  simp only [followArc, ite_eq_right h0, ite_eq_right h1] at hc ⊢
  refine ⟨hc, ?_, ?_⟩
  · intro he
    simp [step, ← he, dist2]
  let u : K := t.val
  let v := vector a u
  let k := u*dist2 a.start a.finish / (v.x^2+v.y^2)
  have hu : 0 ≤ u := by unfold u; exact_mod_cast t.property.1
  have hu' : u ≤ 1 := by unfold u; exact_mod_cast t.property.2
  have hk : 0 ≤ k := by unfold k dist2; positivity
  have e := h.1.trans h.2.symm
  unfold dist2 at e
  have hd : (a.finish.x-a.start.x)*(a.start.x-a.circle.center.x) +
      (a.finish.y-a.start.y)*(a.start.y-a.circle.center.y) ≤ 0 := by
    nlinarith [sq_nonneg (a.finish.x-a.start.x),sq_nonneg (a.finish.y-a.start.y)]
  have hs := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk (sub_nonneg.mpr hu')) hd
  change a.direction.accepts (orient a.start a.finish ⟨a.start.x+k*v.x,a.start.y+k*v.y⟩)
  cases he : a.direction <;> simp [Direction.accepts,orient,v,vector,he] <;>
    linear_combination hs

/-- Rational approximation to tan(πu/4) normalized at the quadrant boundary.
Only timing is approximate, never incidence. -/
def quarterTangent (u : ℚ) : ℚ :=
  let tan := fun (s : ℚ) =>
    let z := s * (355/452)
    z * (105-10*z^2) / (105-45*z^2+z^4)
  tan u / tan 1

/-- At the start the tangent vector has length r, but the diameter chord
has length 2r. Thus tan(θ/2) = 2u/(1-u) in the interpolation parameter u. -/
private def halfTime (t : ℚ) : Time :=
  let z := quarterTangent (2*min t (1-t))
  Time.clamp (if t ≤ 1/2 then z/(2+z) else 1/(1+2*z))

private def opposite (c : Circle K) (p : Point K) : Point K :=
  ⟨2*c.center.x-p.x,2*c.center.y-p.y⟩

/-- Supply a point on the circle instead of taking a possibly irrational square root. -/
def followCircle (c : Circle K) (p : Point K) (dir := Direction.counterclockwise) :
    Animation (Point K) := fun t =>
  let q := opposite c p
  if t.val ≤ 1/2 then followArc ⟨c,p,q,dir⟩ (halfTime (2*t.val))
  else followArc ⟨c,q,p,dir⟩ (halfTime (2*t.val-1))

def sweepCircle (c : Circle K) (p : Point K) (dir := Direction.counterclockwise) :
    Animation (Figure K) := fun t =>
  if t.val = 1 then draw c else Figure.arc ⟨c,p,followCircle c p dir t,dir⟩

@[simp] theorem sweepCircle_finish (c : Circle K) (p : Point K) (d : Direction) :
    sweepCircle c p d Time.finish = draw c := by simp [sweepCircle,Time.finish]

@[simp] theorem followCircle_start (c : Circle K) (p : Point K) (d : Direction) :
    followCircle c p d Time.start = p := by
  norm_num [followCircle,Time.start,halfTime,quarterTangent,Time.clamp,followArc]

@[simp] theorem followCircle_finish (c : Circle K) (p : Point K) (d : Direction) :
    followCircle c p d Time.finish = p := by
  norm_num [followCircle,Time.finish,halfTime,quarterTangent,Time.clamp,followArc]

theorem followCircle_on_circle (c : Circle K) (p : Point K) (d : Direction)
    (h : c.On p) (t : Time) : c.On (followCircle c p d t) := by
  have hq : c.On (opposite c p) := by
    unfold Circle.On at *
    rw [← h]
    simp [opposite,dist2]
    ring
  simp only [followCircle]
  split
  · exact followArc_on_circle ⟨c,p,_,d⟩ ⟨h,hq⟩ _
  · exact followArc_on_circle ⟨c,_,p,d⟩ ⟨hq,h⟩ _

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Each frame is a prefix of the selected arc, including for major arcs. -/
theorem sweepArc_support_subset (a : CircularArc K) (h : a.Valid) (t : Time) :
    (sweepArc a t).support ⊆ (draw a).support := by
  change (Figure.arc _).support ⊆ (Figure.arc a).support
  simpa [Figure.support, Figure.geometry, Figure.arc, mark, Geometry.support] using
    a.prefix_support_subset h (followArc_on a h t)

/-- The accumulated stroke is exact. Coverage uses the final frame, not
surjectivity of the moving endpoint. -/
theorem sweptSupport_sweepArc (a : CircularArc K) (h : a.Valid) :
    (sweepArc a).sweptSupport = (draw a).support := by
  apply Set.Subset.antisymm (Set.iUnion_subset (sweepArc_support_subset a h))
  rw [← sweepArc_finish a]
  exact (sweepArc a).sample_support_subset Time.finish
end Ink.Animation
