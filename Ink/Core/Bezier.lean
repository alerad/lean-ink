namespace Ink
/-- A cubic Bézier curve, by its four control points. -/
structure Cubic (P : Type _) where
  p0 : P
  p1 : P
  p2 : P
  p3 : P
  deriving DecidableEq, Repr

/-- Move the control points. -/
def Cubic.map {P Q : Type _} (f : P → Q) (c : Cubic P) : Cubic Q :=
  ⟨f c.p0, f c.p1, f c.p2, f c.p3⟩

theorem Cubic.map_map {P Q S : Type _} (f : P → Q) (g : Q → S) (c : Cubic P) :
    (c.map f).map g = c.map (g ∘ f) := rfl

/-- The same curve drawn backwards. -/
def Cubic.rev {P : Type _} (c : Cubic P) : Cubic P := ⟨c.p3, c.p2, c.p1, c.p0⟩

theorem Cubic.rev_map {P Q : Type _} (f : P → Q) (c : Cubic P) : (c.map f).rev = c.rev.map f :=
  rfl

namespace Cubic
variable {P Q K : Type _}

/-- de Casteljau subdivision; the halves share the point at parameter t. -/
def split (lerp : P → P → K → P) (c : Cubic P) (t : K) : Cubic P × Cubic P :=
  let a := lerp c.p0 c.p1 t
  let b := lerp c.p1 c.p2 t
  let d := lerp c.p2 c.p3 t
  let u := lerp a b t
  let v := lerp b d t
  let p := lerp u v t
  (⟨c.p0,a,u,p⟩, ⟨p,v,d,c.p3⟩)

def evalWith (lerp : P → P → K → P) (c : Cubic P) (t : K) : P :=
  (c.split lerp t).1.p3

theorem evalWith_map (c : Cubic P) (f : P → Q) (l : P → P → K → P)
    (r : Q → Q → K → Q) (h : ∀ a b t, f (l a b t) = r (f a) (f b) t) (t : K) :
    f (c.evalWith l t) = (c.map f).evalWith r t := by
  simp only [evalWith, split, map, h]
end Cubic
end Ink
