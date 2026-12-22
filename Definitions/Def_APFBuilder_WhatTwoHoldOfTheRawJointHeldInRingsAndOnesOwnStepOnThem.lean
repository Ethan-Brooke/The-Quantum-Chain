/-
name: APFBuilder_WhatTwoHoldOfTheRawJointHeldInRingsAndOnesOwnStepOnThem
title: What two hold of the raw joint, held in rings, and one's own step on them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/605, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. InRings: a list of held rings for each raw joint; number: what they read. 2. Adds: what is held of a sum is the sum.
 3. OwnStep: one's own rings take one knock and the others stay, the same rings at the next step. OwnStepOnce: at one step only.
 4. plus, plus4: sums of raw joints. backFold: the other fold, on which the first's knock goes back.
 5. foldInRings and backInRings: rings that meet the two rules, for the controls.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_with_the_same_moving_and_staying_groups_through_two_knocks_and_a_total_that_reverses_the_staying_groups_reading_is_nought_and_one_knock_is_a_quarter_turn
import Theorems.Thm_APFAuditor_the_four_readings_are_met_by_actual_held_families_and_the_mirrored_family_knocked_once_agrees_from_00_and_parts_from_10
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it

set_option autoImplicit false

namespace Builder.ThroughTheCuts605

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OneStepOrNone APFOccupant.TwoOccupants APFOccupant.RankFour APFPaper6.TurnRule3

open APFPaper6.TwoWays hiding quarter

/-- What two hold, held in rings: for each raw joint, a list of held rings. Nothing is said yet of which list. -/
structure InRings (M : Type*) where
  rings : M → FamilyN 1
  held : ∀ x, settled (rings x)

/-- The number those rings hold, read as every held family is read. -/
def InRings.number {M : Type*} (J : InRings M) (x : M) : G := reading (J.rings x) 0

/-- What is held of a sum of pairs is the sum of what is held (P10's first sentence). -/
def Adds {M : Type*} (plus : M → M → M) (J : InRings M) : Prop :=
  ∀ x y, J.number (plus x y) = J.number x + J.number y

/-- Record 247, ring by ring. When the occupant takes its own step `k`, the rings that are its own take one knock and every
other ring stays; and at its next step the same rings are its own. Which rings are its own is not said. -/
def OwnStep {M : Type*} (k : M → M) (J : InRings M) : Prop :=
  ∀ x, ∃ own rest : FamilyN 1, (own ++ rest).Perm (J.rings x) ∧
    J.number (k x) = reading (advance own ++ rest) 0 ∧
    J.number (k (k x)) = reading (advance (advance own) ++ rest) 0

/-- The same at one step only: the next step may choose its rings afresh. -/
def OwnStepOnce {M : Type*} (k : M → M) (J : InRings M) : Prop :=
  ∀ x, ∃ own rest : FamilyN 1, (own ++ rest).Perm (J.rings x) ∧ J.number (k x) = reading (advance own ++ rest) 0

/-- Sums of raw joints, coordinate by coordinate. -/
def plus (x y : Joint) : Joint := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- The same on the four blocks. -/
def plus4 (R S : Raw4) : Raw4 := ⟨plus R.b00 S.b00, plus R.b01 S.b01, plus R.b10 S.b10, plus R.b11 S.b11⟩

/-- The other fold of a raw block, on which the first's knock goes back. -/
def backFold (x : Joint) : G := ⟨x.a + x.d, x.c - x.b⟩

/-- **6. It can be met,** and by rings that hold something: rings whose number is the fold times one held ring's. -/
def foldInRings : InRings Joint := ⟨fun x => image (fold x), fun x => (actualReadings (fold x)).2.2.1⟩

/-- Rings for the opposite rule, cut so that one step looks right. -/
def backInRings : InRings Joint :=
  ⟨fun x => image (quarter * backFold x) ++ image (backFold x - quarter * backFold x),
    fun _ => join (actualReadings _).2.2.1 (actualReadings _).2.2.1⟩

end Builder.ThroughTheCuts605

section Axioms

open Builder.ThroughTheCuts605

end Axioms
