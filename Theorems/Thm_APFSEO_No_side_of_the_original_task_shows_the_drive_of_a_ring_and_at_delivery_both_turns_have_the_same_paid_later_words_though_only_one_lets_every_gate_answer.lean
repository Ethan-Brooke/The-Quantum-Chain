/-
name: APFSEO_No_side_of_the_original_task_shows_the_drive_of_a_ring_and_at_delivery_both_turns_have_the_same_paid_later_words_though_only_one_lets_every_gate_answer
title: No side of the original task shows the drive of a ring, and at delivery both turns have the same paid later words though only one lets every gate answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the common turn already guarantees" (Closet apf-seo/time-response-sources-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. side_fixed, drive_outside: what the task tells.
 2. delivery: both turns, on the service.
note: So the source of the waiting is still to be found. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_The_keeper_of_the_earlier_rows_is_served_as_well_by_the_seven_step_turn_which_passes_every_test_of_a_finished_knock_and_does_not_stand_up_to_a_gate_that_answers_otherwise
import Theorems.Thm_APFSEO_Once_a_crossing_of_a_settled_ring_is_left_to_settle_it_settles_with_its_drive_crossed_whichever_gates_go_by_row_453_and_the_calculus_alone
import Theorems.Thm_APFSEO_On_the_paid_service_the_five_step_turn_and_the_seven_step_turn_allow_the_same_later_words_after_equal_numbers_of_turns_and_differ_in_a_question_of_the_drive_inside_a_turn
import Definitions.Def_APFSEO_ATurnMadeInSomeNumberOfStepsPutForTheKeepersAnswer
import Definitions.Def_APFSEO_TheMovesOfRow453AsAnswers
import Definitions.Def_APFSEO_TheQuestionOfTheFirstRingsDrive

set_option autoImplicit false

namespace GateSource

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

open Balance365 (Policy control Future pair profile_iff universal)

open RawOrbit (live wordAt roomAt settledBill wires lifted driveTest drive_exact detour)

/-- On these guarded wires every source distinction keeps its answer,
    for *every* prefix, independently of the gate policy. -/
theorem side_fixed (s : Room) (D : Memory → Bool) (hd : APFMark.Words.Delta twoModulators D)
    (l : List Lead) : D (actW s l).2 = D s.2 := by
  obtain ⟨i,rfl⟩ := hd
  induction l generalizing s with
  | nil => rfl
  | cons v l ih =>
    exact (ih (runAt (gate v) s)).trans (gate_side v s.2 i)

/-- The raw drive is readable, yet it is not one of the original
    place-side distinctions, even on two settled cuts of the same trial. -/
theorem drive_outside (p : paid C hr x w s) {f : St → St} {n : ℕ} (run : realizes f n) :
    settledBill C hr x w s f n ∧
    (driveTest C x (wordAt w f n) ↔ (bank s.2 0).1 = false) ∧
    (∀ D : Memory → Bool, APFMark.Words.Delta twoModulators D →
      ¬ (D s.2 = (bank s.2 0).1 ∧
        D (roomAt s f n).2 = (bank (roomAt s f n).2 0).1)) := by
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  have u : bank (roomAt s f n).2 0 = knock (bank s.2 0) := by
    have h : bank (roomAt s f n).2 0 = f^[n] (bank s.2 0) := congrArg Prod.fst (lifted f p n).2
    exact h.trans (run _ a)
  refine ⟨(RawOrbit.boundary _ p _).mpr ?_,?_,?_⟩
  · rw [run _ a,run _ b]
    exact ⟨(complete_cycles _ a 1).2,(complete_cycles _ b 1).2⟩
  · rw [(drive_exact p f n).1,run _ a]
    change (! (bank s.2 0).1) = true ↔ (bank s.2 0).1 = false
    simp
  · rintro D hd ⟨v,z⟩
    rw [u] at z
    have k : (! (bank s.2 0).1) = (bank s.2 0).1 :=
      z.symm.trans ((side_fixed s D hd (wires f n)).trans v)
    cases e : (bank s.2 0).1 <;> simp [e] at k

/-- Full paid futures coincide for these two implementations at delivery,
    even though precisely one permits every local response. -/
theorem delivery (p : paid C hr x w s) :
    settledBill C hr x w s CompletionStudy.tick 5 ∧ settledBill C hr x w s detour 7 ∧
    Future C x (wordAt w CompletionStudy.tick 5) x (wordAt w detour 7) ∧
    FreeGate.robust FreeGate.oneOnly CompletionStudy.tick ∧ ¬FreeGate.robust FreeGate.oneOnly detour :=
  ⟨(drive_outside p ordinary.1).1,(drive_outside p interrupted.1).1,
   (RawOrbit.compare_turns p 1 1).mpr rfl,ordinary.2.2,interrupted.2.2⟩

end GateSource
