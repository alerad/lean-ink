namespace Ink
/-- Row-major linear part, then translation. -/
structure Affine2 (K : Type _) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  deriving DecidableEq, Repr

namespace Affine2
variable {K L : Type _}

/-- Apply the map to a point (computable). -/
def apply [Mul K] [Add K] (m : Affine2 K) (p : K × K) : K × K :=
  (m.a * p.1 + m.b * p.2 + m.e, m.c * p.1 + m.d * p.2 + m.f)

/-- First `n`, then `m`. -/
def comp [Mul K] [Add K] (m n : Affine2 K) : Affine2 K :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d,
    m.a * n.e + m.b * n.f + m.e, m.c * n.e + m.d * n.f + m.f⟩

/-- The identity. -/
def id [OfNat K 0] [OfNat K 1] : Affine2 K := ⟨1, 0, 0, 1, 0, 0⟩

def map (f : K → L) (m : Affine2 K) : Affine2 L :=
  ⟨f m.a, f m.b, f m.c, f m.d, f m.e, f m.f⟩

def ofSvgMatrix (a b c d e f : K) : Affine2 K := ⟨a,c,b,d,e,f⟩
end Affine2
end Ink
