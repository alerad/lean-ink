import Ink.Graphics.Text.Metrics
import Ink.Interaction.Protocol

namespace Ink
inductive Element (R : Type) where
  | shape (s : Shape)
  | text (t : Text)
  | group (children : List (Element R))
  | transform (m : Affine2 Rat) (child : Element R)
  | clip (box : Rect Rat) (child : Element R)
  | interactive (md : Interaction R) (child : Element R)
  | title (description : String) (child : Element R)

structure Page (R : Type := Unit) where
  size : Size
  elements : List (Element R)
  annotations : List (Annotation R) := []
  textMode : TextMode := .live
  font : VectorFont := bundled

def Icon.toPage (i : Icon) (d : Size) : Page Unit :=
  let (x,y,w,h) := i.viewBox
  let m := (Viewport.mk ⟨x,y,w,h⟩ d.rect .meet).down
  {size := d, elements := [.transform m
    (.group (i.shapes.map Element.shape))]}
end Ink
