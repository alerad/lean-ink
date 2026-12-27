import Ink
open Ink

/- What happens if you copy and reflect twice? -/
open Lattice
def seed := Lattice.parse ["..#", ".##", "###", ".##", "..#"]
-- The axis is x = 5/2, between columns 2 and 3.
def tile := doubleV 5 seed
#draw tile
example : mirrorV 5 tile = tile := doubleV_symm 5 seed
example : doubleV 5 tile = tile := doubleV_idem 5 seed

def diagonal : Px 5 := ofRows fun i j => decide (i = j)
def crossImage := mirrorCopy (DihedralGroup.sr 0) diagonal
#draw crossImage
example : crossImage.reflectVertical = crossImage := mirrorCopy_fixed (by decide) diagonal

-- Run with lake env lean --run docs/examples/Symmetry.lean
def main : IO Unit :=
  writePng "docs/assets/tile.png" tile {size := 180}
