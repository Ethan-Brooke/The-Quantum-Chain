/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheSidesForOrientedSquareReadings
title: Sides in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Sides143.lean and its original source and build records.
statement: The two native realizations at one fixed choice of global reversal.
-/
import Theorems.Thm_APFSeeker_the_global_read_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_check_h_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Sides143

open APFOne APFOne.Quarter APFOne.TubesInSpace

open Seeker.Incidence139 (squareFlux)

/-- The two native realizations at one fixed choice of global reversal. -/
def table (checker rev : Bool) : LinksQ :=
  if checker then Patterns139.links (Tube143.pattern rev) else Global143.links rev

def upper (C : NNReal) (b : Bool) (k : Fin 2) (L : LinksQ) : Prop :=
  InClassQO C gTwo (Trial143.launch L b) ⟨gTwo,Word143.full k true⟩

end Seeker.Sides143
