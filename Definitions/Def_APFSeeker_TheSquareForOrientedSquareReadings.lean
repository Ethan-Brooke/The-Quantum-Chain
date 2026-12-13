/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheSquareForOrientedSquareReadings
title: Square in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Square143.lean and its original source and build records.
statement: Keep the canonical tube's signed plane except at the square (0,2).
-/
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_spatial_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Square143

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open Seeker.Incidence139

def sign (neg : Bool) : ZMod 4 := if neg then -1 else 1

/-- Keep the canonical tube's signed plane except at the square (0,2). -/
def pattern (neg : Bool) (x y : ℤ) : ZMod 4 :=
  if x = 0 ∧ y = 2 then sign neg else Geometry142.pattern false x y

def links (neg : Bool) : LinksQ := Patterns139.links (pattern neg)

end Seeker.Square143
