import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Ink.Graphics.Basic
import Ink.Construction.Compose

/-!
# What an icon's paths draw

Story: `Ink.Graphics`.

The meaning of a path is the set of points on it, in the real plane of the icon's user units.
Lines, quadratic and cubic Béziers are exact images of `[0, 1]`; an arc is the elliptical arc
that SVG's endpoint-to-centre conversion (SVG 2, appendix B.2.4, radii enlarged when too small)
determines, so its centre may be irrational while its data stays rational. Transforms act as the
real affine maps (rotations and skews by their real cosines and tangents). What a fill or a
stroke covers is not defined here: these are the curves a fill is bounded by and a pen follows.

* `quadEval`, `elevate`, `eval_elevate`: a quadratic Bézier, and **the cubic with the same
  points**, exactly.
* `vecAngle`, `angleFrom`, `arcPoints`: the points of an SVG arc.
* `Seg.support`, `Contour.pieces`, `Contour.support`: the points of a segment from its start,
  and of a contour (with its closing line).
* `Xform.toFun`, `Xform.listFun`, `Shape.outline`, `Icon.outline`: transforms, and the points on
  a shape's and an icon's contours.
* `Icon.canvas`, `Icon.toTerm?`, `Icon.support_toTerm`: an icon without arcs or rotations as a
  construction on the canvas `[0, 1]²` (`y` up, centred), which **draws exactly the icon's
  outline**, so `drawsSame`, `coveredBy` and `derives` apply to it.
-/

namespace Ink

open Set Real

/-! ## Segments -/

/-- A quadratic Bézier at parameter `t`, by the Bernstein form. -/
noncomputable def quadEval (p c q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (1 - t) ^ 2 • p + (2 * t * (1 - t)) • c + t ^ 2 • q

/-- The cubic drawing the same curve as a quadratic (degree elevation, exact over `ℚ`). -/
def elevate (p c q : Pt) : Cubic Pt :=
  ⟨p, ((p.1 + 2 * c.1) / 3, (p.2 + 2 * c.2) / 3), ((q.1 + 2 * c.1) / 3, (q.2 + 2 * c.2) / 3), q⟩

/-- **The elevated cubic is the quadratic**, at every parameter. -/
theorem eval_elevate (p c q : Pt) (t : ℝ) :
    ((elevate p c q).map toR).eval t = quadEval (toR p) (toR c) (toR q) t := by
  rw [Cubic.eval_eq]
  simp only [elevate, Cubic.map, toR, quadEval]
  ext <;> simp <;> ring

/-- The angle of a vector, in `(−π, π]`. -/
noncomputable def vecAngle (u : ℝ × ℝ) : ℝ := Complex.arg ⟨u.1, u.2⟩

/-- The angle from `u` to `v`, in `(−π, π]`. -/
noncomputable def angleFrom (u v : ℝ × ℝ) : ℝ :=
  vecAngle (u.1 * v.1 + u.2 * v.2, u.1 * v.2 - u.2 * v.1)

/-- **The points of an SVG arc** from `p` to `q`: radii `rx ry`, the `x` axis turned by `deg`
degrees, and the large-arc and sweep flags, by SVG's endpoint-to-centre conversion. An arc with
equal endpoints is omitted (only its point remains on the path); one with a zero radius is a
line. -/
noncomputable def arcPoints (p q : ℝ × ℝ) (rx ry deg : ℝ) (large sweep : Bool) : Set (ℝ × ℝ) :=
  if p = q then {p} else
  if rx = 0 ∨ ry = 0 then segment ℝ p q else
  let rx := |rx|
  let ry := |ry|
  let φ := deg * π / 180
  let co := Real.cos φ
  let si := Real.sin φ
  let dx := (p.1 - q.1) / 2
  let dy := (p.2 - q.2) / 2
  let x₁ := co * dx + si * dy
  let y₁ := -si * dx + co * dy
  let lam := x₁ ^ 2 / rx ^ 2 + y₁ ^ 2 / ry ^ 2
  let rx := if 1 < lam then rx * √lam else rx
  let ry := if 1 < lam then ry * √lam else ry
  let k := (if large = sweep then -1 else 1) *
    √(max 0 ((rx ^ 2 * ry ^ 2 - rx ^ 2 * y₁ ^ 2 - ry ^ 2 * x₁ ^ 2) /
      (rx ^ 2 * y₁ ^ 2 + ry ^ 2 * x₁ ^ 2)))
  let cx₁ := k * rx * y₁ / ry
  let cy₁ := -k * ry * x₁ / rx
  let c : ℝ × ℝ := (co * cx₁ - si * cy₁ + (p.1 + q.1) / 2, si * cx₁ + co * cy₁ + (p.2 + q.2) / 2)
  let u : ℝ × ℝ := ((x₁ - cx₁) / rx, (y₁ - cy₁) / ry)
  let v : ℝ × ℝ := ((-x₁ - cx₁) / rx, (-y₁ - cy₁) / ry)
  let θ := vecAngle u
  let Δ₀ := angleFrom u v
  let Δ := if sweep = false ∧ 0 < Δ₀ then Δ₀ - 2 * π
    else if sweep = true ∧ Δ₀ < 0 then Δ₀ + 2 * π else Δ₀
  (fun s : ℝ => (c.1 + co * (rx * Real.cos (θ + s * Δ)) - si * (ry * Real.sin (θ + s * Δ)),
      c.2 + si * (rx * Real.cos (θ + s * Δ)) + co * (ry * Real.sin (θ + s * Δ)))) '' Icc 0 1

/-- **The points a segment draws** from its start `p`. -/
noncomputable def Seg.support (p : Pt) : Seg → Set (ℝ × ℝ)
  | .line q => segment ℝ (toR p) (toR q)
  | .quad c q => quadEval (toR p) (toR c) (toR q) '' Icc 0 1
  | .cubic c₁ c₂ q => (Cubic.map toR ⟨p, c₁, c₂, q⟩).curve
  | .arc rx ry rot large sweep q => arcPoints (toR p) (toR q) rx ry rot large sweep

/-- The segments of a contour with their starts, the closing line included. -/
def Contour.pieces (c : Contour) : List (Pt × Seg) :=
  c.ends.zip c.segs ++ (if c.closed then [(c.last, .line c.start)] else [])

/-- **The points on a contour.** -/
noncomputable def Contour.support (c : Contour) : Set (ℝ × ℝ) :=
  ⋃ x ∈ c.pieces, x.2.support x.1

/-! ## Transforms, shapes and icons -/

/-- A transform as a map of the real plane. -/
noncomputable def Xform.toFun : Xform → ℝ × ℝ → ℝ × ℝ
  | .matrix a b c d e f => fun p => (a * p.1 + c * p.2 + e, b * p.1 + d * p.2 + f)
  | .rotate deg cx cy => fun p =>
    let t := (deg : ℝ) * π / 180
    (cx + Real.cos t * (p.1 - cx) - Real.sin t * (p.2 - cy),
      cy + Real.sin t * (p.1 - cx) + Real.cos t * (p.2 - cy))
  | .skewX deg => fun p => (p.1 + Real.tan ((deg : ℝ) * π / 180) * p.2, p.2)
  | .skewY deg => fun p => (p.1, p.2 + Real.tan ((deg : ℝ) * π / 180) * p.1)

/-- A transform list, outermost first: the innermost acts first. -/
noncomputable def Xform.listFun (xs : List Xform) : ℝ × ℝ → ℝ × ℝ :=
  xs.foldr (fun x f => x.toFun ∘ f) id

/-- **The points on a shape's contours**, transformed, in the icon's user units. -/
noncomputable def Shape.outline (s : Shape) : Set (ℝ × ℝ) :=
  Xform.listFun s.xf '' ⋃ c ∈ s.contours, c.support

/-- **The points on an icon's contours**, in its user units. -/
noncomputable def Icon.outline (i : Icon) : Set (ℝ × ℝ) := ⋃ s ∈ i.shapes, s.outline

/-! ## Icons as constructions -/

/-- A matrix transform as an exact affine map (rotations and skews have irrational
coefficients in general). -/
def Xform.toAffine2? : Xform → Option (Affine2 ℚ)
  | .matrix a b c d e f => some (Affine2.ofSvgMatrix a b c d e f)
  | _ => none

theorem Xform.toFun_of_toAffine2 {x : Xform} {m : Affine2 ℚ} (h : x.toAffine2? = some m) :
    x.toFun = m.toAff := by
  cases x with
  | matrix a b c d e f =>
    simp only [toAffine2?, Option.some.injEq] at h
    subst h
    funext p
    simp [toFun, Affine2.toAff, Affine2.ofSvgMatrix]
  | rotate => simp [toAffine2?] at h
  | skewX => simp [toAffine2?] at h
  | skewY => simp [toAffine2?] at h

theorem Affine2.toAff_comp (m n : Affine2 ℚ) (p : ℝ × ℝ) :
    (m.comp n).toAff p = m.toAff (n.toAff p) := by
  ext <;> simp [Affine2.comp, Affine2.toAff] <;> ring

/-- Compose exact maps, outermost first. -/
def Affine2.compList (ms : List (Affine2 ℚ)) : Affine2 ℚ := ms.foldr Affine2.comp Affine2.id

theorem Affine2.toAff_compList (ms : List (Affine2 ℚ)) (p : ℝ × ℝ) :
    (Affine2.compList ms).toAff p = ms.foldr (fun m f => m.toAff ∘ f) _root_.id p := by
  induction ms generalizing p with
  | nil => simp [compList, Affine2.id, Affine2.toAff]
  | cons m ms ih =>
    simp only [compList, List.foldr_cons, Function.comp_apply] at *
    rw [Affine2.toAff_comp, ih]

theorem Xform.listFun_of_mapM {xs : List Xform} {ms : List (Affine2 ℚ)}
    (h : xs.mapM Xform.toAffine2? = some ms) : Xform.listFun xs = (Affine2.compList ms).toAff := by
  funext p
  rw [Affine2.toAff_compList]
  induction xs generalizing ms p with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨m, hm, ms', hms', rfl⟩ := h
    simp only [listFun, List.foldr_cons, Function.comp_apply] at *
    rw [Xform.toFun_of_toAffine2 hm, ← ih hms']

/-- A segment as a primitive construction (arcs are not). -/
def pieceTerm? : Pt × Seg → Option Term
  | (p, .line q) => some (.seg p q)
  | (p, .quad c q) => some (.cubic (elevate p c q))
  | (p, .cubic c₁ c₂ q) => some (.cubic ⟨p, c₁, c₂, q⟩)
  | (_, .arc ..) => none

theorem support_pieceTerm {x : Pt × Seg} {t : Term} (h : pieceTerm? x = some t) :
    t.support = x.2.support x.1 := by
  obtain ⟨p, s⟩ := x
  cases s with
  | line q => simp only [pieceTerm?, Option.some.injEq] at h; subst h; rfl
  | quad c q =>
    simp only [pieceTerm?, Option.some.injEq] at h; subst h
    simp only [Term.support, Seg.support, Cubic.curve]
    exact image_congr fun t _ => eval_elevate p c q t
  | cubic c₁ c₂ q => simp only [pieceTerm?, Option.some.injEq] at h; subst h; rfl
  | arc => simp [pieceTerm?] at h

theorem Term.support_ofList (ts : List Term) : (Term.ofList ts).support = ⋃ t ∈ ts, t.support := by
  induction ts with
  | nil => simp [Term.ofList, Term.support]
  | cons t ts ih =>
    cases ts with
    | nil => simp [Term.ofList]
    | cons t' ts =>
      rw [show Term.ofList (t :: t' :: ts) = .overlay t (Term.ofList (t' :: ts)) from rfl,
        Term.support, ih]
      simp

/-- Constructions for every element of a list draw, together, the union of their meanings. -/
theorem support_ofList_mapM {α : Type*} {f : α → Option Term} {g : α → Set (ℝ × ℝ)}
    (hf : ∀ x t, f x = some t → t.support = g x) :
    ∀ {l : List α} {ts : List Term}, l.mapM f = some ts →
      (Term.ofList ts).support = ⋃ x ∈ l, g x := by
  intro l
  induction l with
  | nil => intro ts h; simp at h; subst h; simp [Term.ofList, Term.support]
  | cons x l ih =>
    intro ts h
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts', rfl⟩ := h
    have := ih hts'
    rw [Term.support_ofList] at this ⊢
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
    rw [hf x t ht, this]

/-- A contour as a construction, when it has no arcs. -/
def Contour.toTerm? (c : Contour) : Option Term := (c.pieces.mapM pieceTerm?).map Term.ofList

theorem Contour.support_toTerm {c : Contour} {t : Term} (h : c.toTerm? = some t) :
    t.support = c.support := by
  simp only [toTerm?, Option.map_eq_some_iff] at h
  obtain ⟨ts, hts, rfl⟩ := h
  exact support_ofList_mapM (fun x t h => support_pieceTerm h) hts

/-- A shape as a construction, when it has no arcs and only matrix transforms. -/
def Shape.toTerm? (s : Shape) : Option Term := do
  let ms ← s.xf.mapM Xform.toAffine2?
  let ts ← s.contours.mapM Contour.toTerm?
  return .map (Affine2.compList ms) (Term.ofList ts)

theorem Shape.support_toTerm {s : Shape} {t : Term} (h : s.toTerm? = some t) :
    t.support = s.outline := by
  simp only [toTerm?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨ms, hms, ts, hts, rfl⟩ := h
  rw [Term.support, outline, Xform.listFun_of_mapM hms,
    support_ofList_mapM (fun c t h => Contour.support_toTerm h) hts]

/-- The exact map from an icon's view box onto the canvas `[0, 1]²`: fitted to the longer side,
centred, and turned `y` up. -/
def Icon.canvas (i : Icon) : Affine2 ℚ :=
  let (vx, vy, vw, vh) := i.viewBox
  let s := max vw vh
  ⟨1 / s, 0, 0, -1 / s, (-vx + (s - vw) / 2) / s, 1 + (vy - (s - vh) / 2) / s⟩

/-- **An icon as a construction on the canvas**, when it has no arcs and only matrix
transforms. -/
def Icon.toTerm? (i : Icon) : Option Term :=
  (i.shapes.mapM Shape.toTerm?).map fun ts => .map i.canvas (Term.ofList ts)

/-- **An icon's construction draws exactly its outline**, moved onto the canvas. -/
theorem Icon.support_toTerm {i : Icon} {t : Term} (h : i.toTerm? = some t) :
    t.support = i.canvas.toAff '' i.outline := by
  simp only [toTerm?, Option.map_eq_some_iff] at h
  obtain ⟨ts, hts, rfl⟩ := h
  rw [Term.support, outline, support_ofList_mapM (fun s t h => Shape.support_toTerm h) hts]

end Ink
