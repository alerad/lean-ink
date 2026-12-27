import Ink.Animation.Config
import Ink.Figure

namespace Ink.Animation
variable {σ α β K R : Type}

abbrev Frames (α : Type) := List (Cue × α)

/-- Deferred frames are recomputable. Shared layout needs a first pass over
the bounds; all other policies can go straight to the encoder. -/
class PrepareFrames (α : Type) (β : outParam Type) where
  frame : Deferred α → CameraPolicy → Deferred β

@[instance_reducible] def scenes (project : α → Scene ℚ R) : PrepareFrames α (Scene ℚ R) where
  frame xs policy :=
    let window := match policy with
      | .auto | .shared => some (Camera.fitDeferred xs (fun x => project (x.2 ())))
      | _ => none
    xs.map fun (q,a) => (q,fun _ =>
      let s := project (a ())
      match policy with
      | .auto => if s.bounds.isSome || s.zoom != 1 then s else {s with bounds := window, zoom := 4/5}
      | .shared => {s with bounds := window, zoom := 4/5}
      | .fixed box => {s with bounds := some box, zoom := 1}
      | .animated f => {s with bounds := some (f q.time), zoom := 1}
      | .perFrame => s)

instance : PrepareFrames (Scene K R) (Scene ℚ R) := scenes Scene.projected
instance [Projection K] : PrepareFrames (Figure K R) (Scene ℚ R) :=
  scenes fun d => d.scene.projected
instance (priority := low) [ToFigure K α] [Projection K] : PrepareFrames α (Scene ℚ Unit) :=
  scenes fun a => (draw a).scene.projected
instance (priority := 50) [Drawable α] : PrepareFrames α α where
  frame xs _ := xs

variable [Source σ α] [p : PrepareFrames α β]
def plan (a : σ) (cfg : Config) : Except String (Deferred β) := do
  if cfg.style.dimensions.width = 0 ∨ cfg.style.dimensions.height = 0 then throw "size must be positive"
  return p.frame (← Source.observations a cfg.toScheduleConfig) cfg.camera

def prepare (a : σ) (cfg : Config) : Except String (Frames β) := do
  return (← plan a cfg).map fun (q,f) => (q,f ())
end Ink.Animation
