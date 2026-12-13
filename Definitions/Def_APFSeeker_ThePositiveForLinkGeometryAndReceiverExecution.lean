/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_ThePositiveForLinkGeometryAndReceiverExecution
title: Positive in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Positive142.lean and its original source and build records.
statement: Translate the existing sheared tiling one cell to the right.
-/
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Positive142

open APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.OneRound

open Seeker.Incidence139 Seeker.Rect616

open Seeker.LocalLoop141 (Plane)

/-- Translate the existing sheared tiling one cell to the right. -/
def shape : Set Plane := {p | (p.1-1,p.2) ∈ shearedTiling}

def pattern (x y : ℤ) : ZMod 4 := Geometry142.pattern true (x-1) y

def links := Patterns139.links pattern

end Seeker.Positive142
