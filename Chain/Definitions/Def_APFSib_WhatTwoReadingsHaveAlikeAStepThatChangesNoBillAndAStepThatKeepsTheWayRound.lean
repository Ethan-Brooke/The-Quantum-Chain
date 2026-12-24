/-
name: APFSib_WhatTwoReadingsHaveAlikeAStepThatChangesNoBillAndAStepThatKeepsTheWayRound
title: What two readings have alike, a step that changes no bill, and a step that keeps the way round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: alike, KeepsTheBill, score, KeepsTheWayRound. And the signed score of two readings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes

set_option autoImplicit false

namespace APFSib.HoldFromTheBill

open APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock

variable {S : Type*} [Fintype S]

/-- What two readings have alike: how many outputs they read the same. At one epsilon a record, the bill of drawing what two
readings have alike is epsilon times this. -/
def alike (o o' : S → Bool) : ℕ := (Finset.univ.filter fun p => o p = o' p).card

/-- A step that changes no bill: any two readings have as much alike after it as before. -/
def KeepsTheBill (f : (S → Bool) → S → Bool) : Prop := ∀ o o', alike (f o) (f o') = alike o o'

/-- Alike less unlike. -/
def score (o o' : S → Bool) : ℝ := ∑ p, sg (o p) * sg (o' p)

/-- A step that leaves the way round as it was: what one reading has alike with another knocked is not changed. -/
def KeepsTheWayRound (k f : (S → Bool) → S → Bool) : Prop := ∀ o o', alike (f o) (k (f o')) = alike o (k o')

end APFSib.HoldFromTheBill
