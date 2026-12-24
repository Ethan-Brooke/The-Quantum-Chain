/-
name: APFBuilder_AReadingOfTwoRingsThatTellsNothingOfHowFarEitherHasBeenTurned
title: A reading of two rings that tells nothing of how far either has been turned
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, a check of what each condition does in Sib's page of 08:18; research, under record 196.
status: definitions only.
statement: in words.
 NothingOfEither: wherever one of the two has been turned to, some turn of the other leaves what is held as it was. crossed: the two halves of a raw joint crossed. quarters: four things a quarter turn apart.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_WhatTwoRingsHoldThatSpeaksOfNoOneMemberAlone
import Theorems.Thm_APFSib_what_two_rings_hold_that_speaks_of_neither_alone_is_the_sum_or_the_difference_of_their_turns_and_any_one_of_three_statements_says_the_sum_so_it_is_pairOf

set_option autoImplicit false

namespace APFBuilder.WithoutB01

open APFOccupant.RankFour APFPaper6.TurnRule3 APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.WhoSpokeIsNotSaid APFSib.SpeaksOfNoOneAlone

variable {W : Type*} [AddCommGroup W]

/-- B06 at every raw pair, both ways: wherever one of the two has been turned to, some turn of the other leaves what is held as it
was. So what is held tells nothing of how far either one has been turned. -/
def NothingOfEither (F : Joint → W) : Prop :=
  (∀ i i' j : Fin 4, ∃ j' : Fin 4, F (turnedA i (turnedB j one)) = F (turnedA i' (turnedB j' one))) ∧
  (∀ i j j' : Fin 4, ∃ i' : Fin 4, F (turnedA i (turnedB j one)) = F (turnedA i' (turnedB j' one)))

/-- the two halves crossed: neither the sum nor the difference -/
def crossed (x : Joint) : ℤ × ℤ := (x.a + x.d, x.b + x.c)

/-- the four things held in turn, a quarter turn apart -/
def quarters (u v : W) : Fin 4 → W := ![u, v, -u, -v]

end APFBuilder.WithoutB01
