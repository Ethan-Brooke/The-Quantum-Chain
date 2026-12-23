/-
name: APFSib_ThreeWaysHeldTogetherWithTheFirstOrTheSecondAQuarterTurnOn
title: Three ways held together, with the first or the second a quarter turn on
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. firstOn, secondOn: two pairs at one number, and one pair with the first, or the second, a quarter turn on.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AnEncounterOfTwoOccupantsTheSameUpToRingNamesAndATurnAndNothingMore
import Theorems.Thm_APFSib_if_two_occupants_may_be_put_in_each_others_place_and_what_they_hold_is_fixed_by_their_two_numbers_a_turn_of_either_is_the_same_turn_of_it

set_option autoImplicit false

namespace APFSib.ChangedOver

open APFSib.Liar APFSib.Joining APFSib.TwoLiars

variable {n : ℕ}

/-- Three ways held together: two with both at the number `e`, and one with the first a quarter turn on. -/
def firstOn (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (e : GaussianInt) : Fin n → GaussianInt :=
  B e e + B e e + B (i * e) e

/-- The same with the two changed over: it is the second that is a quarter turn on. -/
def secondOn (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (e : GaussianInt) : Fin n → GaussianInt :=
  B e e + B e e + B e (i * e)

end APFSib.ChangedOver
