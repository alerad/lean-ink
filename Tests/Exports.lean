import Ink.Animation

open Ink

private def dots : Figure ℚ := points [⟨0,0⟩,⟨1,0⟩,⟨2,0⟩]
private def story : Storyboard := do
  Storyboard.appear dots
  Storyboard.wait (1/2)
  Storyboard.caption "A & B"
  Storyboard.wait (1/2)

#guard (Animation.reveal dots Time.start).marks.isEmpty
#guard (Animation.reveal dots (Time.clamp (99/100))).marks.length == 3

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.head!
  let sweep := Animation.sweep ⟨0,0⟩ 1
  let mut prev : Point ℚ := ⟨1,0⟩
  for i in [1:100] do
    let some (.segment _ p) := (sweep (Time.clamp (i/100))).geometry.getLast?
      | throw (IO.userError "missing pen")
    let step := dist2 prev p
    unless dist2 ⟨0,0⟩ p == 1 && 393/100000 < step && step < 396/100000 do
      throw (IO.userError s!"uneven sweep at {i}")
    prev := p
  writeAnimatedSvg (dir / "sweep.svg") sweep
  writePng (dir / "native.png") dots {size := 360, paper := some "black", ink := "white"}
  let cfg : Animation.Config := {fps := 2, duration := 1}
  writeAnimatedSvg (dir / "story.svg") story cfg
  let _ ← writeFrames (dir / "color") story cfg
  let _ ← writeFrames (dir / "native") story {cfg with backend := .native}
  writeGif (dir / "story.gif") story cfg
  writeMp4 (dir / "story.mp4") story cfg
  let sh : Sheet (Figure ℚ) := {items := [("A",dots),("B",dots)], cols := 2}
  writeAnimatedSvg (dir / "sheet.svg") (Animation.constant sh) cfg
  writeAnimatedSvg (dir / "panels.svg") (Animation.constant (dots.beside dots)) cfg
  writeAnimatedSvg (dir / "silent.svg") story {cfg with captions := false}
  -- The last observation is shorter than one tick. Preserve it without stretching time.
  let wide := Icon.ofSvg! "<svg viewBox='0 0 20 10'><circle cx='4' cy='4' r='3'/></svg>"
  let tall := {wide with viewBox := (0,0,10,20)}
  let mixed : Timeline Icon := ⟨#[⟨wide,1,""⟩,⟨tall,1/1000,""⟩]⟩
  let once := {cfg with playback := .once, style := {size := 100, paper := some "white"}}
  writeAnimatedSvg (dir / "mixed.svg") mixed once
  writeGif (dir / "mixed.gif") mixed once
  writeMp4 (dir / "mixed.mp4") mixed {once with backend := .native}
