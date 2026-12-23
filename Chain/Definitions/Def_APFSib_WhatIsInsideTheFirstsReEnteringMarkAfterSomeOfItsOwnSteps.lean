/-
name: APFSib_WhatIsInsideTheFirstsReEnteringMarkAfterSomeOfItsOwnSteps
title: What is inside the first's re-entering mark after some of its own steps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 19:49 and 19:53 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. inside: what is inside after n steps of the first, the second standing there throughout.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatTwoOccupantsHoldWhenTheOneTakesItsRoundAndTheOtherStays
import Theorems.Thm_APFSib_the_second_stays_so_if_any_two_occupants_hold_something_every_two_hold_the_product_and_a_turn_of_either_is_a_turn_of_what_they_hold

set_option autoImplicit false

namespace APFSib.StandsIn

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays

/-- What is inside the first's re-entering mark after `n` of its own steps, the second standing there throughout. -/
def inside (c : CtxN 1) (s : FamilyN 1) : ℕ → FamilyN 1
  | 0 => []
  | n + 1 => advance (inside c s n) ++ arm ((at_ n c 0).2 3) s

end APFSib.StandsIn
