import Ink.Construction.Basic

/-!
# Straight strokes and cubic approximations to ellipses

The control points are exact rationals. For mathematical circles and arcs
use `Circle` and `CircularArc` instead of these cubic approximations.
-/

namespace Ink

/-- A straight stroke. -/
protected def line (p q : ℚ × ℚ) : Term := .seg p q

/-- A vertical stroke at `x` from `y₀` to `y₁`. -/
def vline (x y₀ y₁ : ℚ) : Term := .seg (x, y₀) (x, y₁)

/-- A horizontal stroke at `y` from `x₀` to `x₁`. -/
def hline (y x₀ x₁ : ℚ) : Term := .seg (x₀, y) (x₁, y)

/-- The handle length of a quarter circle drawn as one cubic Bézier curve. -/
def kappa : ℚ := 11 / 20

/-- Map the unit square to the rectangle with opposite corners (x₀,y₀) and (x₁,y₁). -/
def Term.intoBox (t : Term) (x₀ y₀ x₁ y₁ : ℚ) : Term :=
  .map (Affine2.box x₀ y₀ x₁ y₁) t

inductive Quadrant
  | upperLeft | upperRight | lowerRight | lowerLeft
  deriving DecidableEq, Repr

/-- Clockwise quarter curve in the unit square, named by the corner it approaches. -/
def Quadrant.unit : Quadrant → Term
  | .upperLeft => .cubic ⟨(0, 0), (0, kappa), (1 - kappa, 1), (1, 1)⟩
  | .upperRight => .cubic ⟨(0, 1), (kappa, 1), (1, kappa), (1, 0)⟩
  | .lowerRight => .cubic ⟨(1, 1), (1, 1 - kappa), (kappa, 0), (0, 0)⟩
  | .lowerLeft => .cubic ⟨(1, 0), (1 - kappa, 0), (0, 1 - kappa), (0, 1)⟩

/-- Cubic approximation of one quadrant of an axis-aligned ellipse. -/
def quarterEllipse (a : Quadrant) (cx cy rx ry : ℚ) : Term :=
  match a with
  | .upperLeft => a.unit.intoBox (cx - rx) cy cx (cy + ry)
  | .upperRight => a.unit.intoBox cx cy (cx + rx) (cy + ry)
  | .lowerRight => a.unit.intoBox cx (cy - ry) (cx + rx) cy
  | .lowerLeft => a.unit.intoBox (cx - rx) (cy - ry) cx cy

/-- Approximate the ellipse with centre `(cx, cy)` and radii `rx, ry`: four quarter arcs. -/
def ellipse (cx cy rx ry : ℚ) : Term :=
  .overlay (.overlay (quarterEllipse .upperLeft cx cy rx ry) (quarterEllipse .upperRight cx cy rx ry))
    (.overlay (quarterEllipse .lowerRight cx cy rx ry) (quarterEllipse .lowerLeft cx cy rx ry))

/-- Approximate the circle with centre `(cx, cy)` and radius `r`. -/
def circle (cx cy r : ℚ) : Term := ellipse cx cy r r

end Ink
