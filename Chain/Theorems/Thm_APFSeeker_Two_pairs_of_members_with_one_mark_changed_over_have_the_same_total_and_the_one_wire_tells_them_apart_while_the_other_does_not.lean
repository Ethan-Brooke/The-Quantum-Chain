/-
name: APFSeeker_Two_pairs_of_members_with_one_mark_changed_over_have_the_same_total_and_the_one_wire_tells_them_apart_while_the_other_does_not
title: Two pairs of members with one mark changed over have the same total, and the one wire tells them apart while the other does not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 common, switchExample, cooccur, sameVector, witness, test17, exactChoice.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoPairsOfMembersOfTheExample
import Theorems.Thm_APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_single_place
import Theorems.Thm_APFSeeker_From_two_held_rings_the_counting_wire_leaves_in_all_that_can_follow_just_the_total_of_the_two_members_and_the_other_wire_one_thing_more_at_the_same_three_records
import Theorems.Thm_APFSeeker_The_two_families_of_the_example_give_the_same_number_the_same_certified_readings_and_paid_futures_on_the_original_service_and_different_loaded_rooms_on_the_rebuilt
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtOnePlace
import Definitions.Def_APFSeeker_TheWholeHistoryFromTheSourceThroughTheHeldRingsToOneOfTheTwoWires

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open Seeker.Raw376 Seeker.Raw375

theorem common (c a : Bool) : pickup (second (examplePair c a)) =
    pickup (fun _ _ => false) := by
  have h : second (examplePair c a) = fun _ _ => false := by
    funext b t
    cases b <;> rfl
  rw [h]

theorem switchExample (a : Bool) :
    one (0,true) (examplePair false a) = examplePair true a := by
  apply Prod.ext <;> funext i <;> obtain ⟨r,t⟩ := i <;> fin_cases r <;> cases t <;> cases a <;> rfl

theorem cooccur (c a : Bool) : bit (examplePair c a) = !c := by
  cases c <;> cases a <;> rfl

theorem sameVector (c a : Bool) :
    together (examplePair c a) = (2:ℝ) • axis := by
  rw [← Seeker.Raw375.sum c a]
  simp [together,examplePair,pair,APFSib.K1FromTheTable.famNum]

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr in
theorem witness (d a b : Bool) :
    let x := examplePair false a
    let y := examplePair true b
    profile B (inbound x) ≠ profile B (inbound y) ∧
    (profile B (flight d x) = profile B (flight d y) ↔ d = false) := by
  dsimp only
  constructor
  · intro eq
    have e := congrArg bit ((before B hc hr _ _).mp eq)
    rw [cooccur,cooccur] at e
    contradiction
  · rw [settled B hc hr,sameVector,sameVector,cooccur,cooccur]
    simp

include hc hr in
theorem test17 (c a : Bool) :
    InClass B gTwo source ⟨_,(flight true (examplePair c a)).append inspect⟩ ↔
      c = false := by
  rw [(readAfter B hc hr true _).1,cooccur]
  simp

include hc hr in
theorem exactChoice (d : Bool) :
    (∀ i p, profile B (flight d (one i p)) = profile B (flight d p)) ↔ d = false := by
  constructor
  · intro h
    have g := h (0,true) (examplePair false false)
    rw [switchExample] at g
    exact (witness B hc hr d false false).2.mp g.symm
  · rintro rfl i p
    exact (sumState B hc hr _ _).mpr (unchanged p _)

end Seeker.Delivery376
