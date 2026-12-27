namespace Ink
structure Size where
  width : Nat
  height : Nat
  deriving Repr, DecidableEq

def Size.square (n : Nat) : Size := ⟨n,n⟩

structure Rect (K : Type := Rat) where
  x : K
  y : K
  width : K
  height : K
  deriving Repr, DecidableEq

structure Insets where
  top : Rat := 0
  right : Rat := 0
  bottom : Rat := 0
  left : Rat := 0
  deriving Repr, DecidableEq

inductive Aspect | meet | slice | stretch deriving Repr, DecidableEq

def Size.rect (s : Size) : Rect Rat := ⟨0,0,s.width,s.height⟩

namespace Rect
variable (r : Rect Rat)
def right := r.x + r.width
def bottom := r.y + r.height
def center := (r.x+r.width/2,r.y+r.height/2)
def translate (dx dy : Rat) := {r with x := r.x+dx, y := r.y+dy}
def inset (i : Insets) : Rect Rat :=
  ⟨r.x+i.left,r.y+i.top,r.width-i.left-i.right,r.height-i.top-i.bottom⟩
def contains (p : Rat × Rat) : Prop :=
  r.x ≤ p.1 ∧ p.1 ≤ r.right ∧ r.y ≤ p.2 ∧ p.2 ≤ r.bottom
instance (p : Rat × Rat) : Decidable (r.contains p) := by unfold contains; infer_instance

def intersection (b : Rect Rat) : Option (Rect Rat) :=
  let x := max r.x b.x
  let y := max r.y b.y
  let w := min r.right b.right - x
  let h := min r.bottom b.bottom - y
  if w > 0 ∧ h > 0 then some ⟨x,y,w,h⟩ else none

def splitHorizontal (w : Rat) := ({r with width := w},{r with x := r.x+w,width := r.width-w})
def splitVertical (h : Rat) := ({r with height := h},{r with y := r.y+h,height := r.height-h})

/-- Fractional alignment: 0 = leading, 1 = trailing. -/
def align (b : Rect Rat) (u v : Rat := 1/2) :=
  {b with x := r.x+(r.width-b.width)*u, y := r.y+(r.height-b.height)*v}

def cell (cols rows i j : Nat) : Rect Rat :=
  let w := r.width / cols
  let h := r.height / rows
  ⟨r.x+i*w,r.y+j*h,w,h⟩

def grid (cols rows : Nat) :=
  (List.range rows).flatMap fun j => (List.range cols).map fun i => r.cell cols rows i j
end Rect
end Ink
