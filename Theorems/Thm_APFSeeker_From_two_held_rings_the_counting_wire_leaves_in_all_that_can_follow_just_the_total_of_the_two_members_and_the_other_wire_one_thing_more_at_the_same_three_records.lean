/-
name: APFSeeker_From_two_held_rings_the_counting_wire_leaves_in_all_that_can_follow_just_the_total_of_the_two_members_and_the_other_wire_one_thing_more_at_the_same_three_records
title: From two held rings the counting wire leaves in all that can follow just the total of the two members, and the other wire one thing more, at the same three records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 carried, before, settled, sumState, bothSymmetric, readAfter: neither tells which of the two came first.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWholeHistoryFromTheSourceThroughTheHeldRingsToOneOfTheTwoWires
import Theorems.Thm_APFSeeker_After_the_counting_wire_what_can_follow_is_told_by_the_total_of_the_two_members_and_after_the_other_wire_by_the_total_and_whether_both_first_marks_came_on_one_member
import Theorems.Thm_APFSeeker_A_fixed_pick_up_takes_the_first_marks_of_two_members_from_the_two_held_rings_and_sets_the_second_and_leaves_the_room_as_if_the_two_had_been_loaded
import Definitions.Def_APFSeeker_TheTwoHistoriesThatDeliverTwoMembersAndTheLaterQuestionOfCell17
import Definitions.Def_APFSeeker_TheWordThatPicksTheFirstMarksUpFromTheTwoHeldRings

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
theorem carried (d : Bool) (p : Data) :
    Complete B hr false (flight d p) (delivered d p) :=
  extend hc (firstHeld B hc hr p) (wire d) (fun _ => rfl)

include hc hr in
theorem before (p q : Data) :
    profile B (inbound p) = profile B (inbound q) ↔ p = q := by
  have e (x : Data) : profile B (inbound x) = profile B (arrive x) :=
    (profiles hc (firstHeld B hc hr x) (admitted B hc hr false x).1 rfl).mpr
      ⟨fun _ => rfl,fun _ => rfl⟩
  rw [e p,e q,rawAccess B hc hr]

include hc hr in
theorem settled (d : Bool) (p q : Data) :
    profile B (flight d p) = profile B (flight d q) ↔
      together p = together q ∧ (d && bit p) = (d && bit q) := by
  have e (x : Data) : profile B (flight d x) = profile B (answer d x) :=
    (profiles hc (carried B hc hr d x) (admitted B hc hr d x).2 rfl).mpr
      ⟨fun _ => rfl,fun _ => rfl⟩
  rw [e p,e q,classify B hc hr]

include hc hr in
theorem sumState (p q : Data) :
    profile B (flight false p) = profile B (flight false q) ↔ together p = together q := by
  rw [settled B hc hr]; simp

include hc hr in
theorem bothSymmetric (d : Bool) (p : Data) :
    profile B (flight d p) = profile B (flight d p.swap) := by
  apply (settled B hc hr d _ _).mpr
  exact ⟨add_comm _ _,by simp [bit,Bool.or_comm]⟩

include hc in
theorem readAfter (d : Bool) (p : Data) :
    (InClass B gTwo source ⟨_,(flight d p).append inspect⟩ ↔ (d && bit p) = true) ∧
    (charge ((flight d p).append inspect) = keys) ∧
    ((d && bit p) = true → Complete B hr false ((flight d p).append inspect) (delivered d p)) := by
  obtain ⟨h,a,b⟩ := Seeker.Cells151.completeRead B hr false _ _ (carried B hc hr d p) (.inr 17)
  have e : Seeker.Cells151.bit (delivered d p) (.inr 17) = (d && bit p) := additional d p
  rw [e] at h a
  exact ⟨h,b,a⟩

end Seeker.Delivery376
