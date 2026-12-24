/-
name: APFSib_TheFamilyOfTwoArrivalsWithWhatTheSendersMarksTellAndItsTally
title: The family of two arrivals with what the senders' marks tell, and its tally
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one context, Closet 06955c303, 23 December 2026, on the author's word to him of 07:47, "yes - but i want p10 derived"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 arrivals: from each of the two, what its kept marks tell and the joint as its own step leaves it, in no order. tally: all that arrives of one kind, added.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho
import Theorems.Thm_APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same

set_option autoImplicit false

namespace APFSib.NothingTellsThemApart

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill

open APFSib.WhereTheLiarsAre APFSib.WhoSpokeIsNotSaid

variable {Occupant Point : Type*}

/-- What arrives when either of two may have taken its own step: from each, what its kept marks tell and the joint as its
step leaves it. No order, and no name but what the marks tell. -/
def arrivals (tells : Occupant → Point) (a b : Occupant) (R : Raw4) : Multiset (Point × Raw4) :=
  {(tells a, knockFirst R), (tells b, knockSecond R)}

variable [DecidableEq Point]

/-- all that arrives of the kind told `p`, added -/
def tally (tells : Occupant → Point) (a b : Occupant) (R : Raw4) (p : Point) : Raw4 :=
  add4 (if tells a = p then knockFirst R else zero4) (if tells b = p then knockSecond R else zero4)

end APFSib.NothingTellsThemApart
