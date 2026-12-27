import Ink
open Ink Ink.Animation

namespace ArcDemo
def unit : Circle ℚ := ⟨⟨0,0⟩,1⟩
def a : CircularArc ℚ := ⟨unit,⟨1,0⟩,⟨0,1⟩,.counterclockwise⟩
def zeroArc := {a with finish := a.start}
def half := {a with finish := ⟨-1,0⟩}

#guard a.Valid && a.On ⟨3/5,4/5⟩ && !decide (a.On ⟨-1,0⟩)
#guard a.complement.On ⟨-1,0⟩ && a.reverse.On ⟨3/5,4/5⟩
#guard half.On ⟨0,1⟩ && !decide (half.On ⟨0,-1⟩)
#guard zeroArc.On a.start && !decide (zeroArc.On a.finish)
#guard (draw a).reflectHorizontal.geometry ==
  [.arc ⟨unit,⟨1,0⟩,⟨0,-1⟩,.clockwise⟩]
#guard (((draw a).red.ref "arc").only ["arc"]).geometry == [.arc a]
#guard (followArc half (Time.clamp (1/3))) == (⟨0,1⟩ : Point ℚ)
#guard (followCircle unit a.start .clockwise (Time.clamp (1/4))) == (⟨0,-1⟩ : Point ℚ)
#guard (sweepCircle ⟨⟨0,0⟩,2⟩ (⟨1,1⟩ : Point ℚ) .clockwise Time.finish).geometry ==
  [.circle ⟨⟨0,0⟩,2⟩]
#guard (List.range 33).all fun i =>
  [a,a.reverse,a.complement,zeroArc,half].all fun b =>
    decide (b.On (followArc b (Time.clamp (i/32))))

example : SameSide a.start a.finish unit.center ⟨-1,0⟩ := by
  norm_num [SameSide,orient,a,unit]
example : OppositeSide a.start a.finish unit.center ⟨3/5,4/5⟩ := by
  norm_num [OppositeSide,orient,a,unit]
example : (draw a).mapScalars (fun x : ℚ => (x : ℝ)) =
    draw (a.map (fun x : ℚ => (x : ℝ))) := rfl
example : a.reverse.support = a.support := a.reverse_support
example : a.support ∪ a.complement.support = a.circle.locus :=
  a.complement_union (by decide)

example (t : Time) : a.On (followArc a t) := followArc_on a (by norm_num [CircularArc.Valid,Circle.On,dist2,a,unit]) t

example : (sweepArc a.complement).sweptSupport = (draw a.complement).support :=
  sweptSupport_sweepArc _ (by decide +kernel)
example : (sweepArc zeroArc).sweptSupport = (draw zeroArc).support :=
  sweptSupport_sweepArc _ (by decide +kernel)

def demo := sweepArc a.complement + (followArc a.complement).map (fun p => (point p).red)
#animate demo with {playback := .once, fps := 12}
#explore ((draw a).blue.ref "arc")

end ArcDemo

open ArcDemo in
def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.head!
  let pen := followCircle unit a.start .counterclockwise
  let mut prev := a.start
  for i in [1:101] do
    let q := pen (Time.clamp (i/100))
    let step := dist2 prev q
    unless 393/100000 < step && step < 396/100000 do
      throw (IO.userError s!"uneven revolution at {i}")
    prev := q
  for (name,d) in [("minor",draw a),("major",draw a.complement),
      ("reverse",draw a.reverse),("reflected",(draw a).reflectHorizontal),
      ("half",draw half),("zero",draw zeroArc)] do
    let scene := (d.width 4).bound 2
    writePng (dir / (name ++ ".png")) scene {size := 200}
    writeSvg (dir / (name ++ ".svg")) scene {size := 200}

namespace ArcChecks
open ArcDemo
private def shallow := {a with finish := ⟨9999/10001,200/10001⟩}
#guard Camera.fit (Camera.corners (.arc shallow)) == ((9999/10001,0),(1,200/10001))
#guard Camera.fit (Camera.corners (.arc shallow.complement)) == ((-1,-1),(1,1))
#guard Camera.fit (Camera.corners (.arc zeroArc)) == ((1,0),(1,0))
private def rounded := {a with finish := ⟨707107/1000000,707107/1000000⟩}
#guard !decide rounded.Valid && (draw rounded).scene.diagnostics.isEmpty
#guard !(draw {a with finish := ⟨1,1⟩}).scene.diagnostics.isEmpty
end ArcChecks
