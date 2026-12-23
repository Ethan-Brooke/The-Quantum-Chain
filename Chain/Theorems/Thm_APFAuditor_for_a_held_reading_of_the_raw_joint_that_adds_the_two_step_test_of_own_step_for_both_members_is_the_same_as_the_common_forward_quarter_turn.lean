/-
name: APFAuditor_for_a_held_reading_of_the_raw_joint_that_adds_the_two_step_test_of_own_step_for_both_members_is_the_same_as_the_common_forward_quarter_turn
title: For a held reading of the raw joint that adds, the two-step test of own step, for both members, is the same as the common forward quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (269), Closet branch auditor/269-9bb3d8d2, 21 December 2026; research, carried under record 196.
 The first import is replaced by the landed module, as she directs. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A held reading that a knock turns forward by a quarter meets the test: take every ring at the start as moving. Adding is not used.
 2. On the raw joint, for a reading that adds: both members meet the test exactly when a knock of either turns the reading forward by
    a quarter.
 3. The same on all sixteen coordinates, in four blocks.
note: So the test derives nothing below P10's second sentence; it says the same. Record 248 gives the common step, and its content is counted once, inside P10. Later readings are compared, and not the lists of rings at the later cuts. The fixed number may be nought. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_held_in_rings_of_which_the_same_ones_take_each_ones_step_what_two_hold_of_the_raw_joint_turns_once_forward_with_either_and_is_read_off_the_paper_6_joint
import Definitions.Def_APFBuilder_WhatTwoHoldOfTheRawJointHeldInRingsAndOnesOwnStepOnThem

set_option autoImplicit false

namespace Auditor269

open Builder.ThroughTheCuts605

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OneStepOrNone APFOccupant.TwoOccupants APFOccupant.RankFour APFPaper6.TurnRule3

open APFPaper6.TwoWays hiding quarter

/-- A correctly turning reading always satisfies OwnStep by choosing the entire
    initial list as moving. No comparison with a future list is required. -/
theorem own_of_turn {M : Type*} (J : InRings M) (k : M → M)
    (ht : ∀ x, J.number (k x) = quarter * J.number x) : OwnStep k J := by
  intro x
  refine ⟨J.rings x, [], by simp, ?_, ?_⟩
  · rw [List.append_nil, ht]
    exact (step _ (J.held x) 0).symm
  · have h1 : reading (advance (J.rings x)) 0 = quarter * J.number x := step _ (J.held x) 0
    have h2 : reading (advance (advance (J.rings x))) 0 =
        quarter * reading (advance (J.rings x)) 0 := step _ (fixed (J.held x)) 0
    rw [List.append_nil, ht, ht, h2, h1]

/-- On the additive raw block, the two OwnStep conditions are equivalent
    to the common forward turn of the reading. -/
theorem raw_iff (J : InRings Joint) (ha : Adds plus J) :
    (OwnStep knockA J ∧ OwnStep knockB J) ↔
    ∀ x, J.number (knockA x) = quarter * J.number x ∧
      J.number (knockB x) = quarter * J.number x := by
  constructor
  · exact fun h => a_turn_of_either J ha h.1 h.2
  · exact fun h => ⟨own_of_turn J _ (fun x => (h x).1), own_of_turn J _ (fun x => (h x).2)⟩

theorem four_iff (J : InRings Raw4) (ha : Adds plus4 J) :
    (OwnStep knockFirst J ∧ OwnStep knockSecond J) ↔
    ∀ x, J.number (knockFirst x) = quarter * J.number x ∧
      J.number (knockSecond x) = quarter * J.number x := by
  constructor
  · exact fun h => (on_the_four_blocks J ha h.1 h.2).1
  · exact fun h => ⟨own_of_turn J _ (fun x => (h x).1), own_of_turn J _ (fun x => (h x).2)⟩

end Auditor269
