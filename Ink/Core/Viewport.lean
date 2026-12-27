import Ink.Core.Layout
import Ink.Core.Affine

namespace Ink
structure Viewport where
  world : Rect Rat
  screen : Rect Rat
  aspect : Aspect := .meet

structure Camera.Mapping where
  forward : Affine2 Rat
  backward : Affine2 Rat
  clip : Rect Rat

/-- Centred, y-up to y-down. Positive extents required for invertibility. -/
def Viewport.mapping (v : Viewport) : Camera.Mapping :=
  let x := v.screen.width / v.world.width
  let y := v.screen.height / v.world.height
  let (a,d) := match v.aspect with
    | .meet => (min x y, -min x y)
    | .slice => (max x y, -max x y)
    | .stretch => (x,-y)
  let e := v.screen.center.1-a*v.world.center.1
  let f := v.screen.center.2-d*v.world.center.2
  ⟨⟨a,0,0,d,e,f⟩,⟨1/a,0,0,1/d,-e/a,-f/d⟩,v.screen⟩
end Ink

namespace Ink
/-- As for mapping, but the input is already y-down (a page or icon). -/
def Viewport.down (v : Viewport) : Affine2 Rat :=
  let m := v.mapping.forward
  {m with d := -m.d, f := 2*v.screen.center.2-m.f}

def Aspect.svg : Aspect → String
  | .meet => "xMidYMid meet"
  | .slice => "xMidYMid slice"
  | .stretch => "none"
end Ink
