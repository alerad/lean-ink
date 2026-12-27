import Ink.Widget.Draw
import Ink.Figure.Render

namespace Ink
open Lean Server ProofWidgets

/-- A free rational point, a fixed camera and the Lean computations to rerun. -/
structure Draggable where
  initial : Point ℚ
  draw : Point ℚ → Figure ℚ
  checks : Point ℚ → List (String × Bool) := fun _ => []
  bounds : Camera.Box := ((-5,-5),(5,5))
  deriving TypeName

namespace Draggable
structure Frame where
  svg : String
  coords : String
  x : String
  y : String
  checks : Array (String × Bool)
  deriving FromJson, ToJson

def frame (d : Draggable) (p : Point ℚ) : Frame :=
  let (x,y) := (Camera.frame 360 d.bounds 1 1).screen p
  let scene := (d.draw p).window d.bounds.1 d.bounds.2
  ⟨Svg.document (Drawable.svg {size := 360} scene), s!"({p.x}, {p.y})",
    Decimal.rounded 4 x, Decimal.rounded 4 y, (d.checks p).toArray⟩

/-- Input coordinates are tenths of a pixel in the 360 × 360 viewBox. -/
def update (d : Draggable) (x y : Nat) : Frame :=
  d.frame ((Camera.frame 360 d.bounds 1 1).world
    ((min 3600 x : ℕ)/ (10 : ℚ), (min 3600 y : ℕ)/ (10 : ℚ)))

structure Move where
  model : WithRpcRef Draggable
  x : Nat
  y : Nat
  deriving RpcEncodable

@[server_rpc_method] def move (q : Move) : RequestM (RequestTask Frame) :=
  RequestM.asTask do return q.model.val.update q.x q.y

structure Props where
  model : WithRpcRef Draggable
  initial : Frame
  deriving RpcEncodable

/-- One outstanding Lean request per mounted drag view. -/
@[widget_module] def widget : Component Props where
  javascript := include_str "drag.js"

def html (d : Draggable) : MetaM Html := do
  return Html.ofComponent widget ⟨← WithRpcRef.mk d, d.frame d.initial⟩ #[]

end Draggable

syntax "#drag " term : command
macro_rules
  | `(#drag $t:term) => do
    return (← `(#html Ink.Draggable.html $t)).raw.setInfo
      (Lean.SourceInfo.fromRef (← Lean.getRef) (canonical := true))

end Ink
