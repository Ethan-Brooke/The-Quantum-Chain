/-
name: APFSeeker_From_the_original_source_two_rings_can_be_held_each_at_any_of_its_four_phases_at_three_records_with_the_whole_task_kept
title: From the original source two rings can be held each at any of its four phases, at three records with the whole task kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 literalIn, fromSource.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ThePhasesOfTheFirstMarksOfTwoMembersAndTheWordThatHoldsTwoRingsThere
import Theorems.Thm_APFSeeker_On_the_original_service_a_finished_wire_that_leaves_the_listed_marks_on_keeps_the_whole_task_and_what_can_follow_is_then_told_by_the_listed_and_the_inner_marks_alone
import Definitions.Def_APFSeeker_WhatCanFollowAWordOfTheOriginalServiceAtABudget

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

open Seeker.Interface149 (input eight)

open Seeker.Frame194 (paired)

open PortGate093 (literal)

open Seeker.Trial150 (Complete)

theorem literalIn (p : Data) : paired (started p) (first p false,first p true) := by
  unfold started seed
  have aux (a b : Fin 4) :
      paired (acted (seedAt (fun k => if k then b else a)) kept) (a,b) := by
    fin_cases a <;> fin_cases b <;> constructor <;> apply Prod.ext
    all_goals first | rfl | (funext j; fin_cases j <;> rfl)
  have rep : first p = (fun k => if k then first p true else first p false) := by
    funext k; cases k <;> rfl
  exact (congrArg (fun v => paired (acted (seedAt v) kept) (first p false,first p true)) rep).mpr
    (aux _ _)

theorem fromSource (B : NNReal) (hc : 1 ≤ B) (hr : Respects B) (p : Data) :
    Complete B hr false (start p) (started p) ∧ paired (started p) (first p false,first p true) :=
  ⟨extend hc (original B hc hr) _ (fun _ => rfl),literalIn p⟩

end Seeker.Delivery376
