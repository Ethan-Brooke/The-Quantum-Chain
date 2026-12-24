/-
name: APFSeeker_From_one_prepared_room_one_may_deliver_at_once_or_first_change_the_two_members_over_at_one_place_and_both_runs_keep_the_whole_task_at_three_records
title: From one prepared room one may deliver at once or first change the two members over at one place, and both runs keep the whole task at three records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 transfer, relocated, rerouted, intervened, oneStart: after the counting wire nothing later tells which was done.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWireThatChangesTwoMembersOverAtOnePlaceAndTheTwoRunsFromOneRoom
import Theorems.Thm_APFSeeker_Two_pairs_of_members_with_one_mark_changed_over_have_the_same_total_and_the_one_wire_tells_them_apart_while_the_other_does_not
import Definitions.Def_APFSeeker_TheTwoPairsOfMembersOfTheExample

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

open Seeker.Trial150 (Complete)

open Seeker.Raw376

open PortGate093 (literal)

open APFMark.Inside (drawCell)

theorem transfer (p : Data) (b : Bool) (j : port) :
    drawCell twoModulators.dims (placed p).2 (tap b j) =
      drawCell twoModulators.dims kept.2 (literal (bits p b j)) := by
  obtain ⟨r,t⟩ := j
  fin_cases r <;> cases b <;> cases t <;> rfl

theorem relocated (p : Data) (i : port) : acted (route i) (placed p) = placed (one i p) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext k
  have e (b : Bool) (j : port) :
      drawCell twoModulators.dims (placed p).2 (tap (if j = i then !b else b) j) =
      drawCell twoModulators.dims kept.2 (literal (bits (one i p) b j)) := by
    rw [transfer]
    cases b <;> by_cases h : j = i <;> simp [one,switch,bits,h]
  change drawCell twoModulators.dims (placed p).2 ((route i).2 k) =
    drawCell twoModulators.dims kept.2 ((load (one i p)).2 k)
  simp only [route,load,board]
  split
  · exact e _ _
  · rfl

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc in
theorem rerouted (i : port) (d : Bool) (p : Data) :
    Complete B hr false (changeOne i p) (placed (one i p)) ∧
    Complete B hr false (rerun i d p) (delivered d (one i p)) := by
  have a := extend hc (firstHeld B hc hr p) (route i) (fun _ => rfl)
  rw [relocated] at a
  exact ⟨a,extend hc a (wire d) (fun _ => rfl)⟩

include hc hr in
theorem intervened (i : port) (d : Bool) (p : Data) :
    profile B (rerun i d p) = profile B (flight d (one i p)) :=
  (profiles hc (rerouted B hc hr i d p).2 (carried B hc hr d (one i p)) rfl).mpr
    ⟨fun _ => rfl,fun _ => rfl⟩

include hc hr in
theorem oneStart (d a : Bool) :
    let p := examplePair false a
    let i : port := (0,true)
    (profile B (flight d p) = profile B (rerun i d p) ↔ d = false) ∧
    (InClass B gTwo source ⟨_,(flight d p).append inspect⟩ ↔ d = true) ∧
    ¬ InClass B gTwo source ⟨_,(rerun i d p).append inspect⟩ := by
  dsimp only
  rw [intervened B hc hr, switchExample,(readAfter B hc hr d _).1, cooccur]
  refine ⟨(witness B hc hr d a a).2,by simp,?_⟩
  change ¬ profile B (rerun (0,true) d (examplePair false a)) ⟨_,inspect⟩
  rw [intervened B hc hr,switchExample]
  exact fun h => Bool.false_ne_true (by
    have e := (readAfter B hc hr d (examplePair true a)).1.mp h
    simpa only [cooccur,Bool.not_true,Bool.and_false] using e)

end Seeker.Delivery376
