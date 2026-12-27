import Mathlib.Tactic.Linarith
import Ink.Figure.Meaning

namespace Ink.Figure
variable {K R : Type} [Field K] [LinearOrder K] (d : Figure K R)

/-- One proof for all similarities. Only incidence and affine interpolation matter. -/
theorem support_transform (p : Point K → Point K) (l : Line K → Line K)
    (c : Circle K → Circle K) (dir : Direction → Direction) (bij : Function.Bijective p)
    (hl : ∀ a x, (l a).On (p x) ↔ a.On x)
    (hc : ∀ a x, (c a).On (p x) ↔ a.On x)
    (hp : ∀ a b t, p (Point.lerp a b t) = (p a).lerp (p b) t)
    (ho : ∀ (d : Direction) a b q, (dir d).accepts (orient (p a) (p b) (p q)) ↔
      d.accepts (orient a b q)) :
    (d.transform (Geometry.transform p l c dir)).support = p '' d.support := by
  have aux (g : Geometry K) : (g.transform p l c dir).support = p '' g.support := by
    cases g with
    | point => simp [Geometry.transform, Geometry.support]
    | line a =>
      ext x
      constructor
      · obtain ⟨y,rfl⟩ := bij.2 x
        exact fun h => ⟨y,(hl a y).mp h,rfl⟩
      · rintro ⟨y,h,rfl⟩
        exact (hl a y).mpr h
    | circle a =>
      ext x
      constructor
      · obtain ⟨y,rfl⟩ := bij.2 x
        exact fun h => ⟨y,(hc a y).mp h,rfl⟩
      · rintro ⟨y,h,rfl⟩
        exact (hc a y).mpr h
    | arc a =>
      ext x
      obtain ⟨y,rfl⟩ := bij.2 x
      simp only [Set.mem_image, bij.1.eq_iff, exists_eq_right]
      simp [Geometry.transform, Geometry.support, CircularArc.support, CircularArc.On,
        hc, bij.1.eq_iff, ho]
    | segment | ray => simp [Geometry.transform, Geometry.support, Set.image_image, hp]
    | cubic =>
      simp [Geometry.transform, Geometry.support, Set.image_image,
        Cubic.evalWith, Cubic.split, hp]
      rfl
  simp [support, geometry, transform, mapMarks, Function.comp_def, Set.image_iUnion, aux]

theorem support_translate (v : K × K) :
    (d.translate v).support = (fun q => Point.mk (q.x+v.1) (q.y+v.2)) '' d.support := by
  unfold translate
  apply support_transform
  · constructor
    · intro u v h
      simp at h
      apply Point.ext <;> tauto
    · intro q
      exact ⟨⟨q.x-v.1,q.y-v.2⟩, by ext <;> simp⟩
  · intro a q
    simp only [Line.On]
    constructor <;> intro h <;> linear_combination h
  · intro a q
    simp only [Circle.On, dist2]
    ring_nf
  · intros
    ext <;> simp [Point.lerp] <;> ring
  · intro e a b q
    apply iff_of_eq; congr 1
    unfold orient
    ring

theorem support_reflectHorizontal [IsStrictOrderedRing K] :
    (d.reflectHorizontal).support = (fun q => Point.mk (q.x) (-q.y)) '' d.support := by
  unfold reflectHorizontal
  apply support_transform
  · constructor
    · intro u v h
      simp at h
      apply Point.ext <;> tauto
    · intro q
      exact ⟨⟨q.x,-q.y⟩, by ext <;> simp⟩
  · intro a q
    simp only [Line.On]
    constructor <;> intro h <;> linear_combination h
  · intro a q
    simp only [Circle.On, dist2]
    ring_nf
  · intros
    ext <;> simp [Point.lerp]; ring
  · intro e a b q
    rw [show orient ⟨a.x,-a.y⟩ ⟨b.x,-b.y⟩ ⟨q.x,-q.y⟩ = -orient a b q by unfold orient; ring]
    cases e <;> simp [Direction.reverse, Direction.accepts]

theorem support_reflectVertical [IsStrictOrderedRing K] :
    (d.reflectVertical).support = (fun q => Point.mk (-q.x) (q.y)) '' d.support := by
  unfold reflectVertical
  apply support_transform
  · constructor
    · intro u v h
      simp at h
      apply Point.ext <;> tauto
    · intro q
      exact ⟨⟨-q.x,q.y⟩, by ext <;> simp⟩
  · intro a q
    simp only [Line.On]
    constructor <;> intro h <;> linear_combination h
  · intro a q
    simp only [Circle.On, dist2]
    ring_nf
  · intros
    ext <;> simp [Point.lerp]; ring
  · intro e a b q
    rw [show orient ⟨-a.x,a.y⟩ ⟨-b.x,b.y⟩ ⟨-q.x,q.y⟩ = -orient a b q by unfold orient; ring]
    cases e <;> simp [Direction.reverse, Direction.accepts]

theorem support_quarterTurn :
    (d.quarterTurn).support = (fun q => Point.mk (-q.y) (q.x)) '' d.support := by
  unfold quarterTurn
  apply support_transform
  · constructor
    · intro u v h
      simp at h
      apply Point.ext <;> tauto
    · intro q
      exact ⟨⟨q.y,-q.x⟩, by ext <;> simp⟩
  · intro a q
    simp only [Line.On]
    constructor <;> intro h <;> linear_combination h
  · intro a q
    simp only [Circle.On, dist2]
    ring_nf
  · intros
    ext <;> simp [Point.lerp]; ring
  · intro e a b q
    apply iff_of_eq; congr 1
    unfold orient
    ring

theorem support_scale [IsStrictOrderedRing K] (k : Kˣ) :
    (d.scale k).support = (fun q => Point.mk (k.val*q.x) (k.val*q.y)) '' d.support := by
  unfold scale
  apply support_transform
  · constructor
    · intro u v h
      simp [mul_right_inj' k.ne_zero] at h
      apply Point.ext <;> tauto
    · intro q
      exact ⟨⟨q.x/k.val,q.y/k.val⟩, by ext <;> simp [mul_div_cancel₀]⟩
  · intro a q
    simp only [Line.On]
    rw [show a.a * (k.val*q.x) + a.b * (k.val*q.y) = k.val * (a.a*q.x+a.b*q.y) by ring,
      mul_right_inj' k.ne_zero]
  · intro a q
    simp only [Circle.On, dist2]
    rw [show (k.val*q.x-k.val*a.center.x)^2 + (k.val*q.y-k.val*a.center.y)^2 =
      k.val^2*((q.x-a.center.x)^2+(q.y-a.center.y)^2) by ring, mul_right_inj' (pow_ne_zero 2 k.ne_zero)]
  · intros
    ext <;> simp [Point.lerp] <;> ring
  · intro e a b q
    have hk := sq_pos_of_ne_zero k.ne_zero
    rw [show orient ⟨k.val*a.x,k.val*a.y⟩ ⟨k.val*b.x,k.val*b.y⟩ ⟨k.val*q.x,k.val*q.y⟩ = k.val^2 * orient a b q by unfold orient; ring]
    cases e <;> simp only [id_eq, Direction.accepts]
    · exact mul_nonneg_iff_of_pos_left hk
    · constructor <;> intro h <;> nlinarith

end Ink.Figure
