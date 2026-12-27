import Ink.Figure.Inversion
import Ink.Figure.Subdivision
import Ink.Figure.Transform
import Ink.Geometry.Affine
import Ink.Figure.Meaning
import Ink.Figure.Render

/-!
# Exact mathematical figures

See Tests/Quickstart.lean for executable examples. Algebraic incidence lives
in Ink.Geometry.Plane. Figure.mapScalars acts on scalars, not screen coordinates.
Scene.projected is the boundary to approximate display data.
-/

namespace Ink
attribute [simp] Circle.through_map Line.through_map Circle.compass_map
variable {K L R S : Type}

@[simp] theorem draw_point_map (p : Point K) (f : K → L) :
    (draw p).mapScalars f = draw (p.map f) := rfl
@[simp] theorem draw_line_map (l : Line K) (f : K → L) :
    (draw l).mapScalars f = draw (l.map f) := rfl

namespace Figure
@[simp] theorem map_style (d : Figure K R) (f : K → L) (s : Stroke → Stroke) :
    (d.style s).mapScalars f = (d.mapScalars f).style s := by
  apply Figure.ext
  simp [mapScalars, mapMarks, transform, style, Function.comp_def]

@[simp] theorem geometry_label (d : Figure K R) (v : String) :
    (d.label v).geometry = d.geometry := by simp [geometry,mapMarks,label,Function.comp_def]
@[simp] theorem geometry_refs (d : Figure K) (rs : List R) :
    (d.refs rs).geometry = d.geometry := by simp [geometry,mapMarks,refs,Function.comp_def]
@[simp] theorem support_mapRefs [Field K] [LinearOrder K] (d : Figure K R) (f : R → S) :
    (d.mapRefs f).support = d.support := by simp [support]
@[simp] theorem support_label [Field K] [LinearOrder K] (d : Figure K R) (v : String) :
    (d.label v).support = d.support := by simp [support]

/-- Draw a cubic using Ink's existing four-control-point representation. -/
def bezier (c : Cubic (Point K)) := mark (.cubic c.p0 c.p1 c.p2 c.p3)
end Figure

end Ink
