import Ink.Animation
import Ink.Widget.Explore

namespace Ink.Animation
open Lean ProofWidgets
variable {σ α β R : Type}

def Cue.title (q : Cue) := s!"t = {q.time.val}  {q.caption}"
def Cue.duration (q : Cue) := toString (ratToFloat q.seconds)

class Player (β : Type) where
  player : Frames β → Config → MetaM Html

instance [BEq R] [Repr R] : Player (Scene ℚ R) where
  player xs c :=
    let panels : Panels R := ⟨xs.map fun (q,s) => (q.title,s), true,true⟩
    panels.player c.style (xs.map fun x => x.1.duration).toArray (c.playback == .once)

instance (priority := low) [Drawable β] : Player β where
  player xs c := do
    let props : ExplorerProps := {
      linked := false, timeline := true, captions := (xs.map fun x => x.1.title).toArray
      info := Array.replicate xs.length #[], issues := #[]
      durations := (xs.map fun x => x.1.duration).toArray, once := c.playback == .once }
    return Html.ofComponent Explorer props (xs.map fun x => (Drawable.svg c.style x.2).toHtml).toArray

variable [Source σ α] [PrepareFrames α β] [Player β]
def html (a : σ) (cfg : Config) : MetaM Html := do
  match prepare a cfg with
  | .error msg => throwError "{msg}"
  | .ok xs => Player.player xs cfg

syntax "#animate " term (" with " term)? : command
macro_rules
  | `(#animate $t:term) => `(#html Ink.Animation.html $t {})
  | `(#animate $t:term with $c:term) => `(#html Ink.Animation.html $t $c)
end Ink.Animation
