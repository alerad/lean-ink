import Ink.Layout.Laws
import Ink.Graphics.Text.Metrics

namespace Ink.VectorFont
variable (v : VectorFont) (k s : ℚ)

private theorem shift (xs : List Char) (prev : Option Char) (x : ℚ) (gs : Run) :
    (v.place k s prev x gs xs).1 = x + v.gap k s prev xs.head? +
      (v.place k s none 0 [] xs).1 := by
  induction xs generalizing prev x gs with
  | nil => simp [place,gap]
  | cons a xs ih =>
    simp only [place, List.head?_cons]
    rw [ih, ih (some a) (0 + _ + _) _]
    simp only [gap]
    ring

private theorem joinRuns (xs ys : List Char) (prev : Option Char) (x : ℚ) (gs : Run) :
    (v.place k s prev x gs (xs ++ ys)).1 =
      (v.place k s prev x gs xs).1 + v.gap k s (xs.getLast?.orElse fun _ => prev) ys.head? +
        (v.place k s none 0 [] ys).1 := by
  induction xs generalizing prev x gs with
  | nil => exact shift v k s ys prev x gs
  | cons c cs ih =>
    simp only [List.cons_append,place]
    rw [ih]
    cases cs <;> simp [List.getLast?_cons]

private theorem grow (bs : List (Box2 ℚ)) (b : Box2 ℚ) (p : Pt)
    (h : b.contains p ∨ ∃ a ∈ bs, a.contains p) :
    (bs.foldl Box2.union b).contains p := by
  induction bs generalizing b with
  | nil => simpa using h
  | cons c cs ih =>
    apply ih
    simp only [List.mem_cons] at h
    rcases h with h|⟨a,ha,h⟩
    · left
      exact ⟨le_trans (min_le_left ..) h.1,le_trans h.2.1 (le_max_left ..),
        le_trans (min_le_left ..) h.2.2.1,le_trans h.2.2.2 (le_max_left ..)⟩
    · rcases ha with rfl|ha
      · left
        exact ⟨le_trans (min_le_right ..) h.1,le_trans h.2.1 (le_max_right ..),
          le_trans (min_le_right ..) h.2.2.1,le_trans h.2.2.2 (le_max_right ..)⟩
      · exact .inr ⟨a,ha,h⟩

theorem envelope_contains {bs : List (Box2 ℚ)} {a : Box2 ℚ} {p : Pt}
    (ha : a ∈ bs) (hp : a.contains p) : (envelope bs).contains p := by
  cases bs with
  | nil => simp at ha
  | cons b bs =>
    apply grow
    rcases List.mem_cons.mp ha with rfl|h
    · exact .inl hp
    · exact .inr ⟨a,h,hp⟩
end Ink.VectorFont

namespace Ink.Text
open VectorFont

theorem measure_append (t : Text) (v : VectorFont) (a b : String) :
    let k := t.style.font.size / v.unitsPerEm
    let width := fun s => (Text.measure {t with content := s} v).advance
    width (a ++ b) = width a + v.gap k t.style.letterSpacing a.toList.getLast? b.toList.head? +
      width b := by
  simp only [measure,TextMeasurer.measure,VectorFont.run,String.toList_append]
  rw [VectorFont.joinRuns]
  cases a.toList.getLast? <;> rfl

variable {F : Type} [TextMeasurer F]

theorem translate_bounds (t : Text) (v : F) (dx dy : ℚ) :
    ((t.translate dx dy).bounds v) = (t.bounds v).translate dx dy := by
  simp only [bounds,translate,measure,origin,Rect.translate,Rect.right,Rect.bottom]
  by_cases h : (t.rotation == 0) = true <;> simp only [h, Bool.false_eq_true,ite_true,ite_false] <;> ring_nf

theorem fit_contains (t u : Text) (v : F) (r : Rect ℚ) (h : t.fit? v r = some u)
    (p : Pt) (hp : (u.bounds v).contains p) : r.contains p := by
  unfold fit? at h
  dsimp only at h
  split at h
  · rename_i corners
    cases Option.some.inj h
    simp only [Rect.contains] at corners hp ⊢
    exact ⟨corners.1.1.trans hp.1,hp.2.1.trans corners.2.2.1,
      corners.1.2.2.1.trans hp.2.2.1,hp.2.2.2.trans corners.2.2.2.2⟩
  · contradiction

/-- Sound glyph boxes suffice for containment of the unrotated outline.
The hypothesis is in scaled, baseline-relative coordinates. -/
theorem outline_subset_bounds (t : Text) (v : VectorFont) (p : Pt) (rot : t.rotation = 0)
    (h : ∃ b ∈ boxes (t.style.font.size / v.unitsPerEm)
      (v.run t.style.font t.content t.style.letterSpacing).2, b.contains p) :
    let o := t.origin (t.measure v)
    (t.bounds v).contains (p.1+o.1,p.2+o.2) := by
  obtain ⟨b,hb,hp⟩ := h
  have he := envelope_contains hb hp
  simp only [bounds,rot,beq_self_eq_true,ite_true,Rect.contains,Rect.translate,
    Rect.right,Rect.bottom,measure,TextMeasurer.measure,VectorFont.run,Box2.width,Box2.height]
  simp only [Box2.contains,VectorFont.run] at he
  obtain ⟨a,b',c,d⟩ := he
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
end Ink.Text
