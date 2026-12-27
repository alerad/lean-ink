import Ink.Animation.Basic

namespace Ink

/-- Growing polygonal trace of the dependent point. -/
def locus (f : Point ℚ → Point ℚ) (path : Animation (Point ℚ)) (n : Nat) :=
  (path.map f).trace n

/-- Incidence of the moving point, not the chords between samples. -/
theorem locus_on {K : Type} [Field K] {c d : Circle K} {f : Point K → Point K}
    {path : Animation (Point K)} (h : ∀ p, c.On p → d.On (f p))
    (hp : path.Always c.On) : (path.map f).Always d.On := fun t => h _ (hp t)

namespace Morph
variable {R : Type}

private def mix (a b t : ℚ) := a + (b-a)*t

/-- Align line normals before interpolation to avoid a vanishing normal. -/
private def tween? : Geometry ℚ → Geometry ℚ → Option (ℚ → Geometry ℚ)
  | .point a, .point b => some fun t => .point (a.lerp b t)
  | .segment a b, .segment c d => some fun t => .segment (a.lerp c t) (b.lerp d t)
  | .ray a b, .ray c d => some fun t => .ray (a.lerp c t) (b.lerp d t)
  | .circle a, .circle b => some fun t =>
    .circle ⟨a.center.lerp b.center t, mix a.r2 b.r2 t⟩
  | .line a, .line b =>
    let s : ℚ := if a.a*b.a + a.b*b.b < 0 then -1 else 1
    some fun t => .line ⟨mix a.a (s*b.a) t, mix a.b (s*b.b) t, mix a.c (s*b.c) t⟩
  | .cubic a b c d, .cubic e f g h => some fun t =>
    .cubic (a.lerp e t) (b.lerp f t) (c.lerp g t) (d.lerp h t)
  | .arc a, .arc b => if a = b then some fun _ => .arc a else none
  | _, _ => none

private def fade (a : Mark ℚ R) (t : ℚ) : Mark ℚ R :=
  {a with pen.paint.opacity := a.pen.paint.opacity * t}

private def pair (a b : Mark ℚ R) (g : ℚ → Geometry ℚ) (t : ℚ) : Mark ℚ R :=
  let m := if t < 1/2 then a else b
  {m with
    geom := g t, radius := mix a.radius b.radius t,
    pen.width := mix a.pen.width b.pen.width t,
    pen.paint.opacity := mix a.pen.paint.opacity b.pen.paint.opacity t}

private def tracks [BEq R] : List (Mark ℚ R) → List (Mark ℚ R) → List (ℚ → Mark ℚ R)
  | [], bs => bs.map fade
  | a::as, bs =>
    match bs.zipIdx.findSome? fun (b,i) =>
        if a.refs.any b.refs.contains then
          (tween? a.geom b.geom).map fun g => (i, pair a b g)
        else none with
    | none => (fun t => fade a (1-t)) :: tracks as bs
    | some (i,f) => f :: tracks as (bs.eraseIdx i)
end Morph

/-- Match by shared reference, first compatible unused target in drawing order.
Unmatched marks (including anonymous marks) crossfade. -/
def morph {R : Type} [BEq R] (a b : Figure ℚ R) : Animation (Figure ℚ R) :=
  let fs := Morph.tracks a.marks b.marks
  fun t => if t.val = 0 then a else if t.val = 1 then b else ⟨fs.map (· t.val)⟩

@[simp] theorem morph_start {R : Type} [BEq R] (a b : Figure ℚ R) :
    morph a b Time.start = a := by simp [morph, Time.start]

@[simp] theorem morph_finish {R : Type} [BEq R] (a b : Figure ℚ R) :
    morph a b Time.finish = b := by simp [morph, Time.finish]

end Ink
