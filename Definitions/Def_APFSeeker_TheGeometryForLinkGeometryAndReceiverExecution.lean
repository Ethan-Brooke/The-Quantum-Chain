/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheGeometryForLinkGeometryAndReceiverExecution
title: Geometry in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Geometry142.lean and its original source and build records.
statement: The two plane patterns in their common, zero-anchored native link convention.
-/
import Theorems.Thm_APFSeeker_the_local_loop_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Geometry142

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFOccupant.OneRound APFOccupant.LocalHalfTurn

open Seeker.Incidence139 Seeker.LocalLoop141

/-- The two plane patterns in their common, zero-anchored native link convention. -/
def pattern (shear : Bool) (x y : ℤ) : ZMod 4 :=
  if y % 2 = 0 ∧ (x - (if shear then y / 2 else 0)) % 2 = 0 then 1 else 0

def link (shear : Bool) : LinksQ := Patterns139.links (pattern shear)

def shape (shear : Bool) : Set Plane :=
  if shear then shearedTiling else tubeArray (0,0)

end Seeker.Geometry142
