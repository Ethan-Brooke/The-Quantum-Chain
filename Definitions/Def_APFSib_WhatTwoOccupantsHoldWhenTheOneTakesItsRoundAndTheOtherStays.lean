/-
name: APFSib_WhatTwoOccupantsHoldWhenTheOneTakesItsRoundAndTheOtherStays
title: What two occupants hold when the one takes its round and the other stays
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet acab7f48d, e398d79ef and 6f220effb (MSG Sib 651 to 653), 21 December 2026; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. held_together: each context of the first family takes its round, the second family left where it is, side by side.
 2. something_is_held: some two held families hold something.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOnesWayCrossingTheOthersMarkAtEachMomentOfItsReEntry

set_option autoImplicit false

namespace APFSib.SecondStays

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OwnStep

/-- What two hold, the first a family: each of its contexts takes its own round, side by side. -/
def held_together (v : ℕ) (t s : FamilyN 1) : FamilyN 1 := t.flatMap fun c => round 0 v c s

/-- Some two occupants hold something. -/
def something_is_held (v : ℕ) : Prop :=
  ∃ t s : FamilyN 1, settled t ∧ settled s ∧ reading (held_together v t s) 0 ≠ 0

end APFSib.SecondStays
