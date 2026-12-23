/-
name: APFSib_TwoAtOnePlaceAsOneOccupantWithOneOwnStep
title: Two at one place as one occupant with one own step
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, if the two become one, Closet ed6b8b522, 23 December 2026, on the author's question to him of 07:11, "The two become one, so there is no question to ask?"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 AreOne: a step of each of the two is a number of own steps of one. turn, product: the quarter turn, and the product of a raw joint. opposed: one up and one down, less the same changed over.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho
import Theorems.Thm_APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same

set_option autoImplicit false

namespace APFSib.TheTwoBecomeOne

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.WhereTheLiarsAre

open APFSib.TheTwosOwnStep (changeOver)

variable {W : Type*} [AddCommGroup W]

/-- The two are one: a step of the one of them is `k` own steps of it, and a step of the other is `m`. -/
def AreOne (s : W → W) (J : Raw4 → W) (k m : Fin 4) : Prop :=
  (∀ w, s (s w) = -w) ∧ (∀ R, J (knockFirst R) = s^[k.val] (J R)) ∧ (∀ R, J (knockSecond R) = s^[m.val] (J R))

/-- the quarter turn of a pair of whole numbers -/
def turn (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

def product (R : Raw4) : ℤ × ℤ := (R.b00.a - R.b00.d, R.b00.b + R.b00.c)

/-- the opposed pair: one up and one down, less the same changed over -/
def opposed : Raw4 := add4 (raw4 up down) (neg4 (raw4 down up))

end APFSib.TheTwoBecomeOne
