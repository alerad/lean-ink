import Ink.Animation.Basic
import Ink.Graphics.Base

namespace Ink
inductive RasterBackend | native | librsvg deriving BEq
inductive CameraPolicy
  | auto
  | shared
  | fixed (box : Pt × Pt)
  | perFrame
  | animated (camera : Animation (Pt × Pt))

structure Animation.Config extends ScheduleConfig where
  quantization : Quantization := .preserveDuration
  style : Style := {size := 360}
  camera : CameraPolicy := .auto
  captions : Bool := true
  backend : RasterBackend := .librsvg

end Ink
