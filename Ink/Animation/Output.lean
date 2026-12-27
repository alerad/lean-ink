import Ink.Animation.Caption
import Ink.Animation.Prepare

namespace Ink
open Animation
variable {σ α β : Type} [Source σ α] [PrepareFrames α β] [Drawable β]

private structure ExportFrame (δ : Type) where
  value : δ
  extra : Nat
  caption : String
  canvas : Option (Nat × Nat)

private instance {δ : Type} [Drawable δ] : Drawable (ExportFrame δ) where
  svg s f :=
    let node := Drawable.svg s f.value
    let (x,y) := svgSize node s.size
    let (w,h) := f.canvas.getD (x,y)
    let padded := if (w,h) == (x,y) then node else
      svgFrame w h 0 0 w h (s.background 0 0 w h ++
        [.elem "g" [("transform",s!"translate({(w-x)/2} {(h-y)/2})")] [node]])
    captionSvg padded s w h f.extra f.caption
  bitmap s f :=
    let b := Drawable.bitmap s f.value
    let padded := match f.canvas with
      | none => b
      | some (w,h) => if (w,h) == (b.width,b.height) then b else
          (Bitmap.blank w h s.paperByte).blit b ((w-b.width)/2) ((h-b.height)/2)
    captionBitmap padded s f.extra f.caption

/-- Discrete vector frames; the last state freezes in once mode. -/
def writeAnimatedSvg (path : System.FilePath) (a : σ) (cfg : Config := {}) : IO Unit := do
  let xs ← IO.ofExcept (plan a cfg)
  let extra := footer xs cfg
  let total := (xs.map fun x => x.1.seconds).sum
  let mut elapsed : ℚ := 0
  let (w,h) := xs.foldl (fun (acc : Nat × Nat) x =>
    let (a,b) := svgSize (Drawable.svg cfg.style (x.2 ())) cfg.style.size
    (max acc.1 a, max acc.2 b)) (1,1)
  ensureParent path
  let out ← IO.FS.Handle.mk path .write
  out.putStr s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}\" height=\"{h+extra}\" viewBox=\"0 0 {w} {h+extra}\">\n"
  for (q,s) in xs do
    let lo := elapsed / total
    elapsed := elapsed + q.seconds
    let hi := elapsed / total
    let dec := fun (t : ℚ) => toString (ratToFloat t)
    let first := if lo = 0 then "visible" else "hidden"
    let keys := [(0,first)] ++ (if lo > 0 then [(lo,"visible")] else []) ++
      (if hi < 1 then [(hi,"hidden")] else []) ++ [(1,if hi = 1 then "visible" else "hidden")]
    let anim := Xml.elem "animate" [("attributeName","visibility"),("calcMode","discrete"),
      ("dur",dec total ++ "s"),("repeatCount",if cfg.playback == .once then "1" else "indefinite"),
      ("fill","freeze"),("keyTimes",String.intercalate ";" (keys.map fun k => dec k.1)),
      ("values",String.intercalate ";" (keys.map Prod.snd))] []
    let frame : ExportFrame β := ⟨s (),extra,q.caption,some (w,h)⟩
    out.putStr (Xml.elem "g" [("visibility",first)] [anim, Drawable.svg cfg.style frame]).render
  out.putStr "</svg>\n"

private def raster {δ : Type} [Drawable δ] (path : System.FilePath) (s : δ) (c : Config)
    (extra : Nat) (text : String) (canvas : Option (Nat × Nat) := none) :=
  let frame : ExportFrame δ := ⟨s,extra,text,canvas⟩
  match c.backend with
  | .native => writePng path frame c.style
  | .librsvg => writeColorPng path frame c.style

/-- One numbered PNG per observation, with durations returned in seconds. -/
def writeFrames (dir : System.FilePath) (a : σ) (cfg : Config := {}) : IO (List ℚ) := do
  let xs ← IO.ofExcept (plan a cfg)
  let extra := footer xs cfg
  for ((q,s),i) in xs.zipIdx do raster (dir / s!"{i}.png") (s ()) cfg extra q.caption
  return xs.map fun x => x.1.seconds

private def encodeMotion (gif : Bool) (path : System.FilePath) (a : σ) (cfg : Config) : IO Unit := do
  let xs ← IO.ofExcept (plan a cfg)
  let extra := footer xs cfg
  let total := (xs.map fun x => x.1.seconds).sum
  let uniform := xs.all fun x => x.1.seconds * xs.length == total
  let rate : ℚ := if uniform then xs.length / total else cfg.fps
  -- Measure the chosen backend: native and SVG can round dimensions differently.
  let canvas := xs.foldl (fun (acc : Nat × Nat) x =>
    let (w,h) := match cfg.backend with
      | .native =>
        let b := Drawable.bitmap cfg.style (x.2 ())
        (b.width,b.height)
      | .librsvg => svgSize (Drawable.svg cfg.style (x.2 ())) cfg.style.size
    (max acc.1 w,max acc.2 h)) (1,1)
  let reserveLast := cfg.playback == .once && cfg.quantization == .preserveDuration
  let ticks := quantize .preserveDuration total rate 0
  ensureParent path
  IO.FS.withTempDir fun dir => do
    let file := fun (i : Nat) => dir / s!"{i}.png"
    let mut count := 0
    let mut elapsed : ℚ := 0
    for (q,s) in xs do
      elapsed := elapsed + q.seconds
      let stop := quantize cfg.quantization elapsed rate count
      -- Reserve one existing tick rather than extending a once-only movie.
      let stop := if reserveLast && elapsed < total then min stop (ticks-1) else stop
      if stop ≤ count then continue
      raster (file count) (s ()) cfg extra q.caption (some canvas)
      if stop > count+1 then
        let bytes ← IO.FS.readBinFile (file count)
        for j in [count+1:stop] do IO.FS.writeBinFile (file j) bytes
      count := stop
    let opts := if gif then
        #["-filter_complex","[0:v]split[a][b];[a]palettegen[p];[b][p]paletteuse",
          "-loop",if cfg.playback == .once then "-1" else "0","-f","gif"]
      else #["-vf","pad=ceil(iw/2)*2:ceil(ih/2)*2","-c:v","libx264","-pix_fmt","yuv420p",
        "-movflags","+faststart","-f","mp4"]
    let result ← IO.Process.output {cmd := "ffmpeg", env := ← External.rendererEnv, args :=
      #["-nostdin","-v","error","-y","-framerate",s!"{rate.num}/{rate.den}",
        "-i",(dir / "%d.png").toString] ++ opts ++ #[path.toString]}
    unless result.exitCode == 0 do throw (IO.userError result.stderr)

def writeGif (path : System.FilePath) (a : σ) (cfg : Config := {}) :=
  encodeMotion true path a cfg
def writeMp4 (path : System.FilePath) (a : σ) (cfg : Config := {}) :=
  encodeMotion false path a cfg
end Ink
