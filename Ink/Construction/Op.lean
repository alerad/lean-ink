import Ink.Construction.Compose

/-!
# Operations as data, and derivations between drawings

Story: `Ink`.

A derivation takes a drawing through a list of operations and compares the result with another
drawing. Operations are data, so a derivation can be stored, shown and checked; the comparison
can ignore where the drawings sit and how they are scaled.

* `Op`, `Op.apply`, `Op.run`, `Op.label`: pivot mirrors, affine maps (turns, translations), cuts
  along lines, straightening and dropping curves; running a list of them; a short description.
* `Fit`, `Term.normalize`: compare drawings exactly, up to translation, or up to translation and
  an independent positive scaling of each axis. Normalizing moves the bounding box of the
  control points to the origin, and for `scale` onto the unit box.
* `derives`, `support_of_derives`: **`derives src ops dst fit` decides that running `ops` on
  `src` draws, after normalizing, exactly the points of `dst` normalized** (sound, so `decide`
  proves it).
-/

namespace Ink

/-- An operation on drawings. -/
inductive Op
  /-- Apply an exact affine map (a turn, a translation, a mirror, a scaling). -/
  | map (m : Affine2 ℚ)
  /-- Copy across the vertical pivot line `x = a` and overlay the copy. -/
  | mirrorCopyX (a : ℚ)
  /-- Copy across the horizontal pivot line `y = b` and overlay the copy. -/
  | mirrorCopyY (b : ℚ)
  /-- Keep the part in a half-plane. -/
  | cut (h : Half)
  /-- Replace each curve by its chord. -/
  | straighten
  /-- Drop the curves. -/
  | onlyLines
  deriving DecidableEq, Repr

namespace Op

/-- The clockwise quarter turn about the origin. -/
def turnCW : Op := .map (Affine2.turnCW 0 0)
/-- The counterclockwise quarter turn about the origin. -/
def turnCCW : Op := .map (Affine2.turnCCW 0 0)
/-- Keep the part with `x ≤ a`. -/
def cutLeft (a : ℚ) : Op := .cut (.left a)
/-- Keep the part with `x ≥ a`. -/
def cutRight (a : ℚ) : Op := .cut (.right a)
/-- Keep the part with `y ≤ b`. -/
def cutBelow (b : ℚ) : Op := .cut (.below b)
/-- Keep the part with `y ≥ b`. -/
def cutAbove (b : ℚ) : Op := .cut (.above b)

/-- Apply an operation. -/
def apply : Op → Term → Term
  | map m, t => .map m t
  | mirrorCopyX a, t => t.mirrorCopyX a
  | mirrorCopyY b, t => t.mirrorCopyY b
  | cut h, t => t.cut h
  | straighten, t => t.straighten
  | onlyLines, t => t.onlyLines

/-- Run a list of operations, first to last. -/
def run (ops : List Op) (t : Term) : Term := ops.foldl (fun t o => o.apply t) t

/-- A short description of an operation. -/
def label : Op → String
  | map m => if m = Affine2.turnCW 0 0 then "turn" else if m = Affine2.turnCCW 0 0 then "turn back"
      else "move"
  | mirrorCopyX _ => "pivot mirror"
  | mirrorCopyY _ => "horizontal pivot mirror"
  | cut _ => "cut"
  | straighten => "clean"
  | onlyLines => "drop curves"

end Op

/-! ## Comparing up to position and size -/

/-- How two drawings are compared. -/
inductive Fit
  /-- Point for point. -/
  | exact
  /-- Up to translation. -/
  | translate
  /-- Up to translation and an independent positive scaling of each axis. -/
  | scale
  deriving DecidableEq, Repr

/-- Move a drawing to a normal position: its bounding box at the origin (`translate`), or onto
the unit box (`scale`; an axis along which the drawing is flat is only translated). -/
def Term.normalize (f : Fit) (t : Term) : Term :=
  match f, t.bbox with
  | .exact, _ => t
  | _, none => t
  | .translate, some (x₀, y₀, _, _) => .map (Affine2.translate (-x₀) (-y₀)) t
  | .scale, some (x₀, y₀, x₁, y₁) =>
    let w := if x₁ = x₀ then 1 else x₁ - x₀
    let h := if y₁ = y₀ then 1 else y₁ - y₀
    .map ⟨1 / w, 0, 0, 1 / h, -x₀ / w, -y₀ / h⟩ t

theorem Term.normalize_exact (t : Term) : t.normalize .exact = t := rfl

/-- Running `ops` on `src` gives `dst`, compared by `f` (decidable). -/
def derives (src : Term) (ops : List Op) (dst : Term) (f : Fit) : Bool :=
  ((Op.run ops src).normalize f).drawsSame (dst.normalize f)

/-- **A derivation `derives` accepts draws the target, after normalizing both.** -/
theorem support_of_derives {src dst : Term} {ops : List Op} {f : Fit}
    (h : derives src ops dst f = true) :
    ((Op.run ops src).normalize f).support = (dst.normalize f).support :=
  Term.support_eq_of_drawsSame h

end Ink
