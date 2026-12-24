/-
name: APFSib_WhatTwoReadingsKeepAlikeAPriceOnKeptRecordsAndThreeThingsSaidOfSuchAPrice
title: What two readings keep alike, a price on kept records, and three things said of such a price
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, B06 tested (Closet sib/Research/B06_tested_2026-12-23), 23 December 2026, 18:54. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: kept, pays, ReadByItsNumber, HoldsChangeNoBill, Flat, mark. That it is read by its number, that no hold changes it, and that it is flat.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheInstalledSentenceSaidOfAScoreOfFamiliesDrawnSideBySideTheWaysOfAReadingAndTheTallyOfAFamily
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_AStepOnTheReadingsThatKeepsTheTableOfK1
import Definitions.Def_APFSib_AStepOnAListOfOutputsAsATableAndAFiniteGroupOfHoldsThatGoWithOneCommonKnock
import Theorems.Thm_APFSib_The_table_of_K1_is_the_bill_of_what_two_readings_have_alike_and_a_step_on_held_rings_that_keeps_the_table_and_goes_with_the_common_knock_is_a_hold
import Theorems.Thm_APFSib_A_context_in_one_piece_under_a_finite_group_of_its_holds_with_one_reading_that_two_knocks_do_not_bring_back_is_held_rings_and_its_holds_span_all_that_goes_with_the_knock

set_option autoImplicit false

namespace APFSib.PriceOfARecord

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

open APFSib.RingsFromTheKnock APFSib.SaidInBills

variable {n : ℕ}

/-- The records kept when reading `p` is tested for reading `o`: one for each output the two have alike. -/
def kept (o p : Outs n) : Finset (Fin n × Bool) := Finset.univ.filter fun x => o x = p x

/-- **Any price at all:** a number for each set of records kept. What a family pays is what its members pay. -/
def pays (κ : Finset (Fin n × Bool) → ℝ) (o : Outs n) (P : List (Outs n)) : ℝ := (P.map fun p => κ (kept o p)).sum

/-- **Read only through oriented multiplicity:** two families of equally many members, with one number, pay alike for every question. -/
def ReadByItsNumber (κ : Finset (Fin n × Bool) → ℝ) : Prop :=
  ∀ (o : Outs n) (P Q : List (Outs n)), P.length = Q.length → famNum P = famNum Q → pays κ o P = pays κ o Q

/-- **The holds change no bill,** and by some of them any output can come to any other's place. -/
def HoldsChangeNoBill (κ : Finset (Fin n × Bool) → ℝ) : Prop :=
  ∀ x y : Fin n × Bool, ∃ (ρ : Equiv.Perm (Fin n × Bool)) (t : Fin n × Bool → Bool), ρ x = y ∧
    ∀ o p, κ (kept (turn ρ t o) (turn ρ t p)) = κ (kept o p)

/-- **Epsilon for each record kept,** after a fixed charge for the run. -/
def Flat (κ : Finset (Fin n × Bool) → ℝ) : Prop := ∃ eps : ℝ, ∀ D, κ D = κ ∅ + eps * D.card

/-- The reading marked at just the outputs of `D`. -/
def mark (D : Finset (Fin n × Bool)) : Outs n := fun x => decide (x ∈ D)

end APFSib.PriceOfARecord
