namespace Ink
/-- Closed bounds, possibly degenerate. Only the camera chooses a fallback size. -/
structure Box2 (K : Type) where
  minX : K
  minY : K
  maxX : K
  maxY : K
  deriving DecidableEq, Repr

namespace Box2
variable {K : Type}
def singleton (p : K × K) : Box2 K := ⟨p.1,p.2,p.1,p.2⟩
def union [Min K] [Max K] (a b : Box2 K) : Box2 K :=
  ⟨min a.minX b.minX, min a.minY b.minY, max a.maxX b.maxX, max a.maxY b.maxY⟩
def extend [Min K] [Max K] (b : Box2 K) (p : K × K) := b.union (singleton p)
def ofPoints [Min K] [Max K] : List (K × K) → Option (Box2 K)
  | [] => none
  | p::ps => some (ps.foldl extend (singleton p))
def width [Sub K] (b : Box2 K) := b.maxX - b.minX
def height [Sub K] (b : Box2 K) := b.maxY - b.minY
def contains [LE K] (b : Box2 K) (p : K × K) :=
  b.minX ≤ p.1 ∧ p.1 ≤ b.maxX ∧ b.minY ≤ p.2 ∧ p.2 ≤ b.maxY
end Box2
end Ink
