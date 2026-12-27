import Ink.Bridge.IconMeaning
import Ink.Render.Construction
import Ink.Figure.Meaning

namespace Ink
open Set

def Prim.toGeometry : Prim → Geometry ℚ
  | .seg a b => .segment (.ofProd a) (.ofProd b)
  | .cubic c => .cubic (.ofProd c.p0) (.ofProd c.p1) (.ofProd c.p2) (.ofProd c.p3)

/-- Explicit: a figure uses its own camera, not the construction viewport. -/
def Term.toFigure (t : Term) : Figure ℚ :=
  ⟨t.prims.map fun p => {geom := p.toGeometry}⟩

theorem Point.toProd_lerp (a b : Point ℝ) (t : ℝ) :
    (a.lerp b t).toProd = AffineMap.lineMap a.toProd b.toProd t := by
  ext <;> simp [Point.lerp, Point.toProd, AffineMap.lineMap_apply_module] <;> ring

theorem Prim.support_toGeometry (p : Prim) :
    Point.toProd '' (p.toGeometry.map (fun q : ℚ => (q : ℝ))).support = p.support := by
  cases p with
  | seg a b =>
    change Point.toProd '' (Point.lerp (.ofProd (toR a)) (.ofProd (toR b)) '' Icc 0 1) =
      _root_.segment ℝ (toR a) (toR b)
    rw [image_image]
    ext x
    rw [mem_segment_iff_wbtw]
    simp only [mem_image, Point.toProd_lerp, Point.toProd_ofProd]
    rfl
  | cubic c =>
    let d := c.map (Point.ofProd ∘ toR)
    change Point.toProd '' (d.evalWith Point.lerp '' Icc 0 1) = (c.map toR).curve
    rw [image_image]
    exact image_congr fun t _ => Cubic.evalWith_map d Point.toProd Point.lerp
      (fun a b t => AffineMap.lineMap a b t) Point.toProd_lerp t

/-- Cast controls before taking support: rational samples alone are not a real curve. -/
theorem Term.realSupport_toFigure (t : Term) :
    Point.toProd '' t.toFigure.realSupport = t.support := by
  rw [support_eq_prims]
  simp [toFigure, Figure.realSupport, Figure.support, Figure.geometry, Figure.mapScalars,
    Figure.transform, Figure.mapMarks, Function.comp_def, image_iUnion, Prim.support_toGeometry]

theorem Prim.support_toContour (p : Prim) : p.toContour.support = p.support := by
  cases p <;> simp [toContour, Contour.support, Contour.pieces, Contour.ends, Seg.support, support]

/-- The mathematical outline is in SVG user units, before viewport normalization or stroking. -/
theorem Term.outline_toIcon (t : Term) (s : Style) :
    (t.toIcon s).outline = (fun p : ℝ × ℝ => (p.1,-p.2)) '' t.support := by
  rw [support_eq_prims]
  simp [toIcon, toShape, Icon.outline, Shape.outline, Xform.listFun, Xform.toFun,
    Prim.support_toContour]
end Ink
