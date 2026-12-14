/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheShiftForLinkGeometryAndReceiverExecution
title: Shift in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Shift142.lean and its original source and build records.
statement: Translate only the row of lower-left corners at height two one unit right.
-/
import Theorems.Thm_APFSeeker_the_halfspace_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Shift142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFPaper6.TurnRule3 APFOccupant.LocalHalfTurn APFPaper6.TwoWaysGrid

open Seeker.LocalLoop141 Seeker.Incidence139

/-- Translate only the row of lower-left corners at height two one unit right. -/
def offset (y : ℤ) : ℤ := if y = 2 then 1 else 0

def row (x y : ℤ) : Prop := y%2 = 0 ∧ (x-offset y)%2 = 0

instance (x y : ℤ) : Decidable (row x y) := by unfold row; infer_instance

def tiling : Set Plane := {p | row p.1 p.2}

def pattern (x y : ℤ) : ZMod 4 := if row x y then 1 else 0

def links : LinksQ := Patterns139.links pattern

end Seeker.Shift142
