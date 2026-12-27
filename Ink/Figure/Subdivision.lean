import Ink.Figure.Meaning
namespace Ink.Cubic
variable {K : Type} [Field K] (c : Cubic (Point K)) (u t : K)

theorem eval_split_left :
    (c.split Point.lerp u).1.evalWith Point.lerp t = c.evalWith Point.lerp (u*t) := by
  ext <;> simp only [evalWith, split, Point.lerp] <;> ring

theorem eval_split_right :
    (c.split Point.lerp u).2.evalWith Point.lerp t = c.evalWith Point.lerp (u+(1-u)*t) := by
  ext <;> simp only [evalWith, split, Point.lerp] <;> ring
end Ink.Cubic
