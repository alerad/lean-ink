import Mathlib.Analysis.Convex.Segment
import Ink.Core.Affine
import Ink.Core.Bezier
import Ink.Geometry.Square

/-!
# Exact geometry: rational points, segments and cubics

Story: `Ink`.

* `vecR`, `vecM`, `lin`, `lin_mul`, `smul_add_vector`: the linear part of a symmetry, its action on
  vectors; a symmetry moves a point plus a vector to the moved point plus the turned vector.
* `vecRL`, `vecML`, `linL`, `coe_linL`, `smulAff`: each symmetry of the square is an affine map
  of the plane, with linear part `lin g`.
* `image_smul_segment`: a symmetry carries a segment onto the segment of the moved endpoints.
* `qquarter`, `qmirror`, `qact`, `toR`, `toR_qact`: the same symmetries on rational points,
  computable, and agreeing with the real ones after casting.
* `Cubic`, `Cubic.map`, `Cubic.eval`, `Cubic.curve`, `Cubic.eval_map_aff`, `Cubic.image_curve`:
  cubic Bézier curves by de Casteljau; affine maps move them by moving their control points.
* `Cubic.rev`, `Cubic.curve_rev`: a curve drawn backwards draws the same points.
* `Affine2 ℚ`, `Affine2.apply`, `Affine2.toAff`, `Affine2.toR_apply`: exact affine maps with rational
  coefficients, agreeing with the real ones; `box`, `translate`, `scale`, `reflectVertical`, `reflectHorizontal`,
  `turnCW`, `turnCCW`, `halfTurn`, `comp` build them.
-/

namespace Ink

open DihedralGroup Set
open scoped Ink

local notation "D4" => DihedralGroup 4

/-! ## Linear parts -/

/-- The quarter turn of vectors. -/
def vecR (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- The mirror of vectors. -/
def vecM (v : ℝ × ℝ) : ℝ × ℝ := (-v.1, v.2)

theorem isSquare_vec : IsSquare vecR vecM :=
  ⟨fun _ => by simp [vecR], fun _ => by simp [vecM], fun _ => by simp [vecR, vecM]⟩

/-- The linear part of a symmetry: its action on vectors. -/
def lin (g : D4) : ℝ × ℝ → ℝ × ℝ := d4Act vecR vecM g

theorem lin_mul (g h : D4) (v : ℝ × ℝ) : lin (g * h) v = lin g (lin h v) :=
  d4Act_mul isSquare_vec g h v

theorem iterate_quarter_add (k : ℕ) (p v : ℝ × ℝ) :
    quarter^[k] (p + v) = quarter^[k] p + vecR^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact Prod.ext (by simp [quarter, vecR]; ring) (by simp [quarter, vecR])

/-- **A symmetry moves a point plus a vector to the moved point plus the turned vector.** -/
theorem smul_add_vector (g : D4) (p v : ℝ × ℝ) : g • (p + v) = g • p + lin g v := by
  cases g with
  | r i => exact iterate_quarter_add i.val p v
  | sr i =>
    show mirror (quarter^[i.val] (p + v)) = mirror (quarter^[i.val] p) + vecM (vecR^[i.val] v)
    rw [iterate_quarter_add]
    exact Prod.ext (by simp [mirror, vecM, Prod.map]; ring) (by simp [mirror, vecM, Prod.map])

/-! ## The symmetries as affine maps -/

/-- The quarter turn of vectors, as a linear map. -/
def vecRL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.prod (-LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)

/-- The mirror of vectors, as a linear map. -/
def vecML : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.prod (-LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

/-- The linear part of a symmetry, as a linear map. -/
def linL : D4 → (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)
  | r i => vecRL ^ i.val
  | sr i => vecML * vecRL ^ i.val

theorem coe_linL (g : D4) : ⇑(linL g) = lin g := by
  have hR : ⇑vecRL = vecR := rfl
  have hM : ⇑vecML = vecM := rfl
  cases g with
  | r i => rw [linL, Module.End.coe_pow, hR]; rfl
  | sr i => rw [linL, Module.End.coe_mul, Module.End.coe_pow, hR, hM]; rfl

/-- **Each symmetry of the square is an affine map.** -/
def smulAff (g : D4) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := g • p
  linear := linL g
  map_vadd' p v := by
    show g • (v + p) = linL g v + g • p
    rw [add_comm v p, smul_add_vector, coe_linL, add_comm]

theorem coe_smulAff (g : D4) : ⇑(smulAff g) = fun p => g • p := rfl

/-- **A symmetry carries a segment onto the segment of the moved endpoints.** -/
theorem image_smul_segment (g : D4) (a b : ℝ × ℝ) :
    (fun p => g • p) '' segment ℝ a b = segment ℝ (g • a) (g • b) :=
  image_segment ℝ (smulAff g) a b

/-! ## Rational points -/

/-- The quarter turn of rational points. -/
def qquarter (p : ℚ × ℚ) : ℚ × ℚ := (1 - p.2, p.1)

/-- The mirror of rational points. -/
def qmirror (p : ℚ × ℚ) : ℚ × ℚ := (1 - p.1, p.2)

/-- The symmetries of the square on rational points (computable). -/
def qact (g : D4) : ℚ × ℚ → ℚ × ℚ := d4Act qquarter qmirror g

/-- A rational point as a real point. -/
def toR (p : ℚ × ℚ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem toR_qquarter_iterate (k : ℕ) (p : ℚ × ℚ) :
    toR (qquarter^[k] p) = quarter^[k] (toR p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    simp [toR, qquarter, quarter]

/-- **The rational symmetries are the real ones.** -/
theorem toR_qact (g : D4) (p : ℚ × ℚ) : toR (qact g p) = g • toR p := by
  cases g with
  | r i => exact toR_qquarter_iterate i.val p
  | sr i =>
    show toR (qmirror (qquarter^[i.val] p)) = mirror (quarter^[i.val] (toR p))
    rw [← toR_qquarter_iterate]
    simp [toR, qmirror, mirror, Prod.map]

/-! ## Cubic Bézier curves -/

/-- The point at parameter `t`, by de Casteljau's construction. -/
noncomputable def Cubic.eval (c : Cubic (ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  c.evalWith (fun a b t => AffineMap.lineMap a b t) t

/-- The curve: the points at parameters `0 ≤ t ≤ 1`. -/
noncomputable def Cubic.curve (c : Cubic (ℝ × ℝ)) : Set (ℝ × ℝ) := c.eval '' Icc 0 1

/-- **Affine maps move a cubic by moving its control points.** -/
theorem Cubic.eval_map_aff (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (c : Cubic (ℝ × ℝ)) (t : ℝ) :
    (c.map f).eval t = f (c.eval t) := by
  simp only [Cubic.eval, Cubic.evalWith, Cubic.split, Cubic.map, AffineMap.apply_lineMap]

theorem Cubic.image_curve (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (c : Cubic (ℝ × ℝ)) :
    f '' c.curve = (c.map f).curve := by
  rw [Cubic.curve, Cubic.curve, image_image]
  exact image_congr fun t _ => (c.eval_map_aff f t).symm

/-- The Bernstein form of the curve. -/
theorem Cubic.eval_eq (c : Cubic (ℝ × ℝ)) (t : ℝ) :
    c.eval t = (1 - t) ^ 3 • c.p0 + (3 * t * (1 - t) ^ 2) • c.p1 + (3 * t ^ 2 * (1 - t)) • c.p2 +
      t ^ 3 • c.p3 := by
  simp only [Cubic.eval, Cubic.evalWith, Cubic.split, AffineMap.lineMap_apply_module]
  ext <;> simp <;> ring

theorem Cubic.eval_rev (c : Cubic (ℝ × ℝ)) (t : ℝ) : c.rev.eval t = c.eval (1 - t) := by
  rw [Cubic.eval_eq, Cubic.eval_eq]
  simp only [Cubic.rev]
  ext <;> simp <;> ring

/-- **A curve drawn backwards draws the same points.** -/
theorem Cubic.curve_rev (c : Cubic (ℝ × ℝ)) : c.rev.curve = c.curve := by
  ext x
  simp only [Cubic.curve, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, (Cubic.eval_rev c t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [Cubic.eval_rev, sub_sub_cancel]⟩

/-! ## Exact affine maps -/

namespace Affine2
theorem apply_comp {K : Type} [Semiring K] (m n : Affine2 K) (p : K × K) :
    (m.comp n).apply p = m.apply (n.apply p) := by
  ext <;> simp [comp, apply, mul_add, add_mul, mul_assoc, add_assoc, add_left_comm, add_comm]

/-- The map on the real plane. -/
def toAff (m : Affine2 ℚ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := ((m.a : ℝ) * p.1 + (m.b : ℝ) * p.2 + (m.e : ℝ),
    (m.c : ℝ) * p.1 + (m.d : ℝ) * p.2 + (m.f : ℝ))
  linear := LinearMap.prod ((m.a : ℝ) • LinearMap.fst ℝ ℝ ℝ + (m.b : ℝ) • LinearMap.snd ℝ ℝ ℝ)
    ((m.c : ℝ) • LinearMap.fst ℝ ℝ ℝ + (m.d : ℝ) • LinearMap.snd ℝ ℝ ℝ)
  map_vadd' p v := by
    ext <;> simp <;> ring

/-- **The rational map is the real one.** -/
theorem toR_apply (m : Affine2 ℚ) (p : ℚ × ℚ) : toR (m.apply p) = m.toAff (toR p) := by
  ext <;> simp [toR, apply, toAff]

/-- Translate by `(dx, dy)`. -/
def translate (dx dy : ℚ) : Affine2 ℚ := ⟨1, 0, 0, 1, dx, dy⟩

/-- Scale by `sx` and `sy` about the origin. -/
def scale (sx sy : ℚ) : Affine2 ℚ := ⟨sx, 0, 0, sy, 0, 0⟩

/-- Place the unit box `[0, 1]²` onto the box with corners `(x₀, y₀)` and `(x₁, y₁)`
(translation and scaling of each axis; reversed corners flip that axis). -/
def box (x₀ y₀ x₁ y₁ : ℚ) : Affine2 ℚ := ⟨x₁ - x₀, 0, 0, y₁ - y₀, x₀, y₀⟩

/-- Mirror across the vertical line `x = a`: `x ↦ 2a − x`. -/
def reflectVertical (a : ℚ) : Affine2 ℚ := ⟨-1, 0, 0, 1, 2 * a, 0⟩

/-- Mirror across the horizontal line `y = b`: `y ↦ 2b − y`. -/
def reflectHorizontal (b : ℚ) : Affine2 ℚ := ⟨1, 0, 0, -1, 0, 2 * b⟩

/-- The clockwise quarter turn about `(cx, cy)`. -/
def turnCW (cx cy : ℚ) : Affine2 ℚ := ⟨0, 1, -1, 0, cx - cy, cy + cx⟩

/-- The counterclockwise quarter turn about `(cx, cy)`. -/
def turnCCW (cx cy : ℚ) : Affine2 ℚ := ⟨0, -1, 1, 0, cx + cy, cy - cx⟩

/-- The half turn about `(cx, cy)`. -/
def halfTurn (cx cy : ℚ) : Affine2 ℚ := ⟨-1, 0, 0, -1, 2 * cx, 2 * cy⟩

private def turns (n : ℕ) : Affine2 ℚ :=
  (Affine2.comp (turnCCW (1/2) (1/2)))^[n] id

def ofD4 : D4 → Affine2 ℚ
  | .r i => turns i.val
  | .sr i => (reflectVertical (1/2)).comp (turns i.val)

theorem ofD4_real (g : D4) (p : ℝ × ℝ) : (ofD4 g).toAff p = g • p := by
  have ht (n : ℕ) : (turns n).toAff p = quarter^[n] p := by
    induction n with
    | zero => ext <;> simp [turns, id, toAff]
    | succ n ih =>
      rw [Function.iterate_succ_apply' quarter, ← ih]
      rw [show turns (n+1) = (turnCCW (1/2) (1/2)).comp (turns n) from Function.iterate_succ_apply' _ _ _]
      ext <;> simp [toAff, comp, turnCCW, quarter]; ring
  cases g with
  | r i => exact ht i.val
  | sr i =>
    change ((reflectVertical (1/2)).comp (turns i.val)).toAff p = mirror (quarter^[i.val] p)
    rw [← ht]
    ext <;> simp [toAff, comp, reflectVertical, mirror]; ring

theorem ofD4_apply (g : D4) (p : ℚ × ℚ) : (ofD4 g).apply p = qact g p := by
  have h := (toR_apply (ofD4 g) p).trans ((ofD4_real g _).trans (toR_qact g p).symm)
  simpa [toR, Prod.ext_iff] using h
end Affine2

end Ink
