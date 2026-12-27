import Ink.Geometry.Inversion
import Ink.Figure.Basic

namespace Ink
variable {K R : Type}

def GeneralizedCircle.toGeometry : GeneralizedCircle K → Geometry K
  | .line l => .line l
  | .circle c => .circle c

instance : ToFigure K (GeneralizedCircle K) := ⟨fun g => mark g.toGeometry⟩

variable [Field K] [DecidableEq K]

/-- Unlike a similarity, inversion can change the kind of a mark. We don't
approximate bounded curves by inverting just their endpoints. -/
def Geometry.invert (g : Geometry K) (c : Circle K) : Option (Geometry K) :=
  match g with
  | .point p => (c.invertPoint p).map Geometry.point
  | .line l => (c.invertLine l).map GeneralizedCircle.toGeometry
  | .circle b => (c.invertCircle b).map GeneralizedCircle.toGeometry
  | _ => none

/-- All or nothing: retain the order, style and references of every mark. -/
def Figure.invert (d : Figure K R) (c : Circle K) : Option (Figure K R) := do
  let marks ← d.marks.mapM fun m => do
    return {m with geom := ← m.geom.invert c}
  return ⟨marks⟩

end Ink
