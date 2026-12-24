/-
name: APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho
title: The two arrivals, their sum, their difference, and a receiver that does not say who
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, two speak and one place hears, Closet 71d7c6a49, 22 December 2026, on the author's word to him of 22:07, "We need to make the full argument"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 added, differed: the two arrivals added, and one counted for and the other against. AddsUp, DoesNotSayWho: what is received adds, and is the same with the arrivals changed over. forAndAgainst: the control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoLiarsWhoAccuseEachOther
import Theorems.Thm_APFSib_what_is_turned_over_when_both_step_is_where_the_two_are_one_liar_what_stands_still_is_where_each_denies_the_other_and_twice_a_joint_is_one_of_each

set_option autoImplicit false

namespace APFSib.WhoSpokeIsNotSaid

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.WhereTheLiarsAre

def zero4 : Raw4 := ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩

/-- the two arrivals, added -/
def added (R : Raw4) : Raw4 := add4 (knockFirst R) (knockSecond R)

/-- the one arrival counted for and the other against -/
def differed (R : Raw4) : Raw4 := add4 (knockFirst R) (neg4 (knockSecond R))

variable {W : Type*} [AddCommGroup W]

/-- what is received of two arrivals adds -/
def AddsUp (F : Raw4 → Raw4 → W) : Prop := ∀ X Y X' Y', F (add4 X X') (add4 Y Y') = F X Y + F X' Y'

/-- what is received does not say which arrival is from whom -/
def DoesNotSayWho (F : Raw4 → Raw4 → W) : Prop := ∀ X Y, F X Y = F Y X

/-- **The control.** Received with one counted for and the other against, it adds up, it says who spoke, and the turns are opposite. -/
def forAndAgainst (J : Raw4 → W) (X Y : Raw4) : W := J X - J Y

end APFSib.WhoSpokeIsNotSaid
