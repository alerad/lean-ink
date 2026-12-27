import Ink
open Ink

private def diagonal : Term := .seg (0,0) (1,1)
#guard (diagonal.intoBox 2 3 5 7).prims == [.seg (2,3) (5,7)]
#guard (quarterEllipse .upperLeft 2 3 5 7).bbox == some (-3,3,2,10)
#guard (quarterEllipse .upperRight 2 3 5 7).bbox == some (2,3,7,10)
#guard (quarterEllipse .lowerLeft 2 3 5 7).bbox == some (-3,-4,2,3)
#guard (quarterEllipse .lowerRight 2 3 5 7).bbox == some (2,-4,7,3)
#guard (ellipse 2 3 5 7).bbox == some (-3,-4,7,10)

private def style : Style := {size := 32, pen := 1/8}
private def image := Drawable.bitmap style diagonal
#guard image.width == 32 && image.height == 32
#guard image.get 1 30 == 0 && image.get 30 1 == 0 && image.get 1 1 == 255
#guard (Drawable.bitmap style Term.empty).get 16 16 == 255
#guard (Drawable.bitmap style (Term.seg (1/2,1/2) (1/2,1/2))).get 16 16 == 0

private def wash : Layer := {term := diagonal, pen := 1/8, ink := {opacity := 1/2}}
private def overlay : Layers := ⟨[wash,wash]⟩
#guard ((toSvg overlay).splitOn "<svg").length == 2
#guard overlay.toIcon.shapes.length == 2
#guard let gray := (Drawable.bitmap style overlay).get 16 15
       gray > 60 && gray < 68

#print axioms Ink.Term.support_eq_prims
#print axioms Ink.Term.realSupport_toFigure
#print axioms Ink.Term.outline_toIcon
#print axioms Ink.Term.support_subset_bounds
#print axioms Ink.Icon.support_toTerm
#print axioms Ink.Prim.clip_support_subset
#print axioms Ink.Term.support_eq_of_drawsSame
