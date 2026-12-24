/-
name: APFSeeker_After_the_counting_wire_what_can_follow_is_told_by_the_total_of_the_two_members_and_after_the_other_wire_by_the_total_and_whether_both_first_marks_came_on_one_member
title: After the counting wire what can follow is told by the total of the two members, and after the other wire by the total and whether both first marks came on one member
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 admitted, classify, rawAccess, justSum, exchange, inspectPaid: before either wire the two members are told apart whole.
note: Both wires are chosen, and nothing asks for the first. P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoHistoriesThatDeliverTwoMembersAndTheLaterQuestionOfCell17
import Theorems.Thm_APFSeeker_On_the_original_service_a_finished_wire_that_leaves_the_listed_marks_on_keeps_the_whole_task_and_what_can_follow_is_then_told_by_the_listed_and_the_inner_marks_alone
import Theorems.Thm_APFSeeker_A_second_fixed_wire_of_the_same_form_keeps_the_total_and_one_thing_more_whether_some_member_carried_both_first_marks
import Theorems.Thm_APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_places_one_likes
import Definitions.Def_APFSeeker_WhatCanFollowAWordOfTheOriginalServiceAtABudget
import Definitions.Def_APFSeeker_TheWireThatKeepsOneThingMore
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtSomePlacesAndNotAtOthers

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

open Seeker.Raw376

open Seeker.Trial150 (Complete)

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc in
theorem admitted (d : Bool) (p : Data) :
    Complete B hr false (arrive p) (placed p) ∧
    Complete B hr false (answer d p) (delivered d p) := by
  have h : Complete B hr false (arrive p) (placed p) :=
    extend hc (original B hc hr) (load p) (fun _ => rfl)
  exact ⟨h,extend hc h (wire d) (fun _ => rfl)⟩

include hc hr in
theorem classify (d : Bool) (p q : Data) :
    profile B (answer d p) = profile B (answer d q) ↔
      together p = together q ∧ (d && bit p) = (d && bit q) := by
  rw [profiles hc (admitted B hc hr d p).2 (admitted B hc hr d q).2 rfl]
  exact ⟨fun h => (completeBits d p q).mp h.2,
    fun h => ⟨fun _ => rfl,(completeBits d p q).mpr h⟩⟩

include hc hr in
theorem rawAccess (p q : Data) :
    profile B (arrive p) = profile B (arrive q) ↔ p = q := by
  constructor
  · intro eq
    have a := (profiles hc (admitted B hc hr false p).1 (admitted B hc hr false q).1 rfl).mp eq
    have e : unpacked (placed p) = unpacked (placed q) :=
      Prod.ext (funext fun i => a.2 (addr false i)) (funext fun i => a.2 (addr true i))
    rwa [entered,entered] at e
  · rintro rfl
    rfl

include hc hr in
theorem justSum (p q : Data) :
    profile B (answer false p) = profile B (answer false q) ↔ together p = together q := by
  rw [classify B hc hr];simp

include hc hr in
theorem exchange (d : Bool) (p : Data) :
    profile B (answer d p) = profile B (answer d p.swap) := by
  apply (classify B hc hr d _ _).mpr
  exact ⟨add_comm _ _,by simp [bit,Bool.or_comm]⟩

include hc in
theorem inspectPaid (d : Bool) (p : Data) :
    (InClass B gTwo source ⟨_,(answer d p).append inspect⟩ ↔ (d && bit p) = true) ∧
    (charge ((answer d p).append inspect) = keys) ∧
    ((d && bit p) = true → Complete B hr false ((answer d p).append inspect) (delivered d p)) := by
  obtain ⟨h,a,b⟩ := Seeker.Cells151.completeRead B hr false _ _ (admitted B hc hr d p).2 (.inr 17)
  have e : Seeker.Cells151.bit (delivered d p) (.inr 17) = (d && bit p) := additional d p
  rw [e] at h a
  exact ⟨h,b,a⟩

end Seeker.Delivery376
