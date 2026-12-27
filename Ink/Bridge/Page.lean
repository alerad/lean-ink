import Ink.Layout.Laws
import Ink.Figure.Render

namespace Ink.Camera.Mapping
def point (m : Mapping) (p : Point ℚ) := Point.ofProd (m.screen p)

theorem screen_lerp (m : Mapping) (a b : Point ℚ) (t : ℚ) :
    m.point (a.lerp b t) = (m.point a).lerp (m.point b) t := by
  ext <;> simp [point,screen,Point.ofProd,Point.toProd,Affine2.apply,Point.lerp] <;> ring

theorem screen_cubic (m : Mapping) (c : Cubic (Point ℚ)) (t : ℚ) :
    m.point (c.evalWith Point.lerp t) = (c.map m.point).evalWith Point.lerp t :=
  c.evalWith_map _ _ _ m.screen_lerp t

private theorem undo (a b x : ℚ) (h : a ≠ 0) :
    1/a * (a*x+b) + -b/a = x := by field_simp; ring

theorem roundtrip (v : Viewport) (p : Pt)
    (ha : v.mapping.forward.a ≠ 0) (hd : v.mapping.forward.d ≠ 0) :
    v.mapping.backward.apply (v.mapping.forward.apply p) = p := by
  cases v with
  | mk r s aspect =>
    cases aspect <;> simp only [Viewport.mapping,Affine2.apply,zero_mul,add_zero,zero_add] at * <;>
      exact Prod.ext (undo _ _ _ ha) (undo _ _ _ hd)

theorem meet_preserves_similarity (r s : Rect ℚ) (p q : Point ℚ) :
    let m := (Viewport.mk r s .meet).mapping
    dist2 (m.point p) (m.point q) = m.forward.a^2 * dist2 p q := by
  simp [point,screen,Viewport.mapping,Affine2.apply,Point.ofProd,Point.toProd,dist2]
  ring

private theorem axis (x w y h k p : ℚ) (hw : 0 < w) (hk : 0 ≤ k)
    (fit : k ≤ h/w) (lo : x ≤ p) (hi : p ≤ x+w) :
    y ≤ k*p+(y+h/2-k*(x+w/2)) ∧ k*p+(y+h/2-k*(x+w/2)) ≤ y+h := by
  have := (le_div_iff₀ hw).mp fit
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo hk,mul_le_mul_of_nonneg_left hi hk]

theorem meet_contains_world (r s : Rect ℚ) (p : Pt)
    (rw' : 0 < r.width) (rh : 0 < r.height) (sw : 0 ≤ s.width) (sh : 0 ≤ s.height)
    (hp : r.contains p) :
    s.contains ((Viewport.mk r s .meet).mapping.forward.apply p) := by
  obtain ⟨xl,xh,yl,yh⟩ := hp
  have hk := le_min (div_nonneg sw rw'.le) (div_nonneg sh rh.le)
  have hx := axis r.x _ s.x _ _ p.1 rw' hk (min_le_left _ _) xl xh
  have hy := axis r.y _ s.y _ _ p.2 rh hk (min_le_right _ _) yl yh
  simp only [Rect.contains,Rect.right,Rect.bottom,Viewport.mapping,Affine2.apply,Rect.center,
    zero_mul,add_zero,zero_add]
  exact ⟨hx.1,hx.2,by linarith [hy.2],by linarith [hy.1]⟩
end Ink.Camera.Mapping
