import Ink.Page.Raster
import Ink.Widget.Animate

namespace Ink
variable {R : Type}
partial def Element.refs : Element R → List R
  | .interactive m e => m.refs ++ e.refs
  | .clip _ e | .title _ e | .transform _ e => e.refs
  | .group xs => xs.flatMap Element.refs
  | _ => []

def Page.panel (p : Page R) (s : Style := {}) (title : String := "") : ExplorePanel R :=
  ⟨title,(fun ids => p.svg s ids),p.elements.flatMap Element.refs,p.annotations,[]⟩

instance : Explorable (Page R) R := ⟨fun p => ⟨[p.panel],true,false⟩⟩

instance [BEq R] [Repr R] : Animation.Player (Page R) where
  player xs c :=
    let panels := xs.map fun (q,p) => p.panel c.style q.title
    (ExploreDocument.mk panels true true).html (xs.map fun x => x.1.duration).toArray
      (c.playback == .once)
end Ink
