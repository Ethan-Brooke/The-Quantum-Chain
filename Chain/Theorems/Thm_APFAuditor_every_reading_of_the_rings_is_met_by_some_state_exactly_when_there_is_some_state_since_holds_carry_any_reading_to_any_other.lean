/-
name: APFAuditor_every_reading_of_the_rings_is_met_by_some_state_exactly_when_there_is_some_state_since_holds_carry_any_reading_to_any_other
title: Every reading of the rings is met by some state exactly when there is some state, since holds carry any reading to any other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 286, Closet a75dddbca, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. anyOutput: from any state, one hold to the seat and one from it end at any reading wanted.
 2. everyIffOccupied: given states, their outputs, and holds that act on the outputs as holds do, every reading is met exactly when there is a state.
note: So the clause "every" of the rebuilt occupant adds no B02 on an occupied context: call 8 and record 193 give it. That there is an occupant at each width is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CompletedRunsOnAnOccupantWhatTwoReadingsHaveAlikeATestOfAnObjectAndTheRunThatDrawsWhatReadsMarked
import Theorems.Thm_APFSib_each_score_of_a_test_with_a_preparation_is_the_bill_of_one_completed_run_on_the_occupants_own_context_less_half_of_the_whole_bill

set_option autoImplicit false

namespace APFAuditor.Occupied286

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings

variable {g : ℕ} {X : Type} (outs : X → Outs (g + 1))
    (act : Hold (g + 1) → X → X) (acts : ∀ h x, outs (act h x) = h.act (outs x))

include acts in
theorem anyOutput (x : X) (v : Outs (g + 1)) :
    outs (act (fromSeat v) (act (toSeat (outs x)) x)) = v := by
  have top : (toSeat (outs x)).act (outs x) = fun _ => true :=
    every_reading_has_a_test (outs x)
  rw [acts, acts, top, every_reading_is_reached_from_the_seat]

include acts in
theorem everyIffOccupied :
    (∀ v : Outs (g + 1), ∃ x, outs x = v) ↔ Nonempty X := by
  constructor
  · intro h
    obtain ⟨x, _⟩ := h (fun _ => true)
    exact ⟨x⟩
  · rintro ⟨x⟩ v
    exact ⟨_, anyOutput outs act acts x v⟩

end APFAuditor.Occupied286
