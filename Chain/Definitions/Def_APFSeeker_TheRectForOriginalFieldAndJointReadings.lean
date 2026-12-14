/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheRectForOriginalFieldAndJointReadings
title: Rect in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Rect616.lean and its original source and build records.
statement: Compare the nonzero flags of opposite external circuits on each square.
-/
import Theorems.Thm_APFSeeker_the_local_loop_statements_for_original_field_and_joint_readings
import Theorems.Thm_APFSeeker_the_edge_pairs_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Rect616

open APFOne APFOne.Quarter APFOccupant.LocalHalfTurn

open APFOne.TilingUnderH (K corner tubeArray)

open APFOne.TubesInSpace (closure)

open APFOne.SibsFluxClosure (loopCount)

open APFPaper6.MarkGrid (ahead)

open Seeker.Incidence139 (squareFlux)

open Seeker.LocalLoop141 (Plane reachedTurns serves)

open Seeker.TrialField140 (liftRoom)

open Seeker.ServedGeometry140 (room)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Domain089 (afterService89)

def xy (L : LinksQ) (x y z : ℤ) : ZMod 4 := squareFlux L 2 (x,y,z)

def planeTurns (L : LinksQ) (z : ℤ) : Set Plane := {p | xy L p.1 p.2 z ≠ 0}

/-- The external circuit round the two squares incident to the horizontal edge
    from (x,y) to (x+1,y), counterclockwise starting at (x,y-1). -/
def horizontal (L : LinksQ) (x y z : ℤ) : ZMod 4 :=
  L 0 ⟨x,y-1,z⟩ + L 1 ⟨x+1,y-1,z⟩ + L 1 ⟨x+1,y,z⟩ -
  L 0 ⟨x,y+1,z⟩ - L 1 ⟨x,y,z⟩ - L 1 ⟨x,y-1,z⟩

/-- The corresponding external circuit for the vertical edge from (x,y)
    to (x,y+1), counterclockwise starting at (x-1,y). -/
def vertical (L : LinksQ) (x y z : ℤ) : ZMod 4 :=
  L 0 ⟨x-1,y,z⟩ + L 0 ⟨x,y,z⟩ + L 1 ⟨x+1,y,z⟩ -
  L 0 ⟨x,y+1,z⟩ - L 0 ⟨x-1,y+1,z⟩ - L 1 ⟨x-1,y,z⟩

/-- Compare the nonzero flags of opposite external circuits on each square. -/
def agrees (L : LinksQ) (z : ℤ) : Prop := ∀ x y : ℤ,
    (horizontal L x y z ≠ 0 ↔ horizontal L x (y+1) z ≠ 0) ∧
    (vertical L x y z ≠ 0 ↔ vertical L (x+1) y z ≠ 0)

end Seeker.Rect616
