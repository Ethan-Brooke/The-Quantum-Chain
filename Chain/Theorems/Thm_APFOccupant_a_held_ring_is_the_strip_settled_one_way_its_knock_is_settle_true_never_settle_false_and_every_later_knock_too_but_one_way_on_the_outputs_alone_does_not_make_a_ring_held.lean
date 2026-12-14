/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-12, pass 642; not gated, not reviewed)
name: APFOccupant_a_held_ring_is_the_strip_settled_one_way_its_knock_is_settle_true_never_settle_false_and_every_later_knock_too_but_one_way_on_the_outputs_alone_does_not_make_a_ring_held
title: A held ring is the strip settled one way: its knock is settle true, never settle false, and so is every
 later knock; but one way on the outputs alone does not make a ring held
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 428 (20:19), handing this seat the held/settled correspondence that Auditor 150 named: the kept-record
 site is SideAndRing.held (eightStep's fixed point, the ring settled on its side), while reading (c), ruled
 14:56, reads a kept record as the strip's form settled to one way, pass 607's StripRecord.settle (round or
 roundBack). The author to the builder, 21:25: "Update", after this seat's offer of 20:10. Built on K1's ring
 (row of the K1 side-and-ring file), the master's theorem that a held ring knocked is held with its outputs a
 quarter turned (APFOne.TheFamilyOnTheRing), K1's "a settled ring stays" and pass 607's settle.
status: PROVED (standard axioms).
statement: Outputs read as signs, mark 3 then mark 7, true as minus one. (1) A held ring knocked is held, and its
 outputs knocked are pass 607's settle true (the round) of its outputs. (2) They are never settle false (the
 round back). (3) So of the two ways, exactly one is the knock's on a held ring, and it is the same one at every
 held ring: the wiring's. (4) Every later knock runs the same way. (5) A held ring stays drawn: run any number of
 steps with its input kept, it is as it was. (6) Control: an unheld ring can have its outputs run one way at every
 knock, so one way on the outputs alone does not make a ring held. (7) Control: some unheld ring's knock runs the
 other way (an existence statement, one witness), so being unheld does not fix the way.
note: What it ties. A mark that stays drawn (held) is a form whose round is settled to one way, the wiring's: held
 gives settled one way. The converse fails on the outputs alone (6): the fixed point does work that one way does
 not. So reading (c) can stand in for the kept-record sentence at the held site only if its "settled" is read as
 held (the ring settled, its way then one), not as one way on the outputs; that is a reading for the author, and
 whether it counts is the Auditor's to judge. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsFormSettledToOneWayAndTheBillEpsilonForEachFormDrawnAndNothingElse
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input

set_option autoImplicit false

namespace APFOccupant.HeldIsSettledOneWay

open APFPaper5.K1.SideAndRing (St held knock)
open APFMark.Inside (signZ)

/-- **1.** A held ring knocked is held, and its outputs read as signs are pass 607's settle true of its
outputs: the round. -/
theorem a_held_ring_knocked_is_held_and_its_outputs_are_settle_true (z : St) (hz : held z) :
    held (knock z) ∧
      (signZ ((knock z).2 3), signZ ((knock z).2 7)) =
        APFOccupant.StripRecord.settle true (signZ (z.2 3), signZ (z.2 7)) := by
  obtain ⟨hk, h3, h7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  refine ⟨hk, ?_⟩
  rw [h3, h7]
  cases z.2 7 <;> simp [APFOccupant.StripRecord.settle, APFOccupant.StripForm.round,
    APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter, signZ]

/-- **2.** On a held ring the knock is never settle false: never the round back. -/
theorem on_a_held_ring_the_knock_is_never_settle_false (z : St) (hz : held z) :
    (signZ ((knock z).2 3), signZ ((knock z).2 7)) ≠
      APFOccupant.StripRecord.settle false (signZ (z.2 3), signZ (z.2 7)) := by
  rw [(a_held_ring_knocked_is_held_and_its_outputs_are_settle_true z hz).2]
  cases z.2 3 <;> cases z.2 7 <;> decide

/-- **3.** So of the two ways exactly one is the knock's on a held ring, and it is the same at every held ring. -/
theorem on_a_held_ring_the_knocks_way_is_one_and_it_is_true (z : St) (hz : held z) (s : Bool) :
    (signZ ((knock z).2 3), signZ ((knock z).2 7)) =
        APFOccupant.StripRecord.settle s (signZ (z.2 3), signZ (z.2 7)) ↔ s = true := by
  constructor
  · intro h
    cases s
    · exact absurd h (on_a_held_ring_the_knock_is_never_settle_false z hz)
    · rfl
  · rintro rfl
    exact (a_held_ring_knocked_is_held_and_its_outputs_are_settle_true z hz).2

/-- **4.** Every later knock of a held ring runs the same way. -/
theorem every_later_knock_of_a_held_ring_is_settle_true (z : St) (hz : held z) (n : Nat) :
    held (knock^[n] z) ∧
      (signZ ((knock^[n + 1] z).2 3), signZ ((knock^[n + 1] z).2 7)) =
        APFOccupant.StripRecord.settle true (signZ ((knock^[n] z).2 3), signZ ((knock^[n] z).2 7)) := by
  have hn : ∀ m : Nat, held (knock^[m] z) := by
    intro m
    induction m with
    | zero => exact hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (a_held_ring_knocked_is_held_and_its_outputs_are_settle_true _ ih).1
  refine ⟨hn n, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (a_held_ring_knocked_is_held_and_its_outputs_are_settle_true _ (hn n)).2

/-- **5.** A held ring stays drawn: run any number of steps with its input kept, it is as it was. -/
theorem a_held_ring_stays_drawn (z : St) (hz : held z) (k : Nat) :
    LawsOfForm.settle LawsOfForm.eightStep z.1 k z.2 = z.2 :=
  APFPaper5.K1.while_the_input_stays_a_settled_ring_stays LawsOfForm.eightStep z.1 z.2 hz k

/-- The ring of control 6, input not crossed and marks 4 and 7 drawn: unheld, its knock held and one way. -/
private theorem control_ring_six_unheld_its_knock_held_and_one_way :
    ¬ held (false, ![false, false, false, false, true, false, false, true]) ∧
      held (knock (false, ![false, false, false, false, true, false, false, true])) ∧
      (signZ ((knock (false, ![false, false, false, false, true, false, false, true])).2 3),
          signZ ((knock (false, ![false, false, false, false, true, false, false, true])).2 7)) =
        APFOccupant.StripRecord.settle true
          (signZ (![false, false, false, false, true, false, false, true] 3),
            signZ (![false, false, false, false, true, false, false, true] 7)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold held; decide
  · unfold held knock; decide
  · unfold knock; decide

/-- **6. Control: one way on the outputs alone does not make a ring held.** An unheld ring whose outputs run the
round at its knock and at every knock after. -/
theorem control_an_unheld_ring_can_run_one_way_at_every_knock :
    ∃ z : St, ¬ held z ∧ ∀ n : Nat,
      (signZ ((knock^[n + 1] z).2 3), signZ ((knock^[n + 1] z).2 7)) =
        APFOccupant.StripRecord.settle true (signZ ((knock^[n] z).2 3), signZ ((knock^[n] z).2 7)) := by
  obtain ⟨hnot, hk, h1⟩ := control_ring_six_unheld_its_knock_held_and_one_way
  refine ⟨_, hnot, fun n => ?_⟩
  cases n with
  | zero => simpa using h1
  | succ m =>
    have h := (every_later_knock_of_a_held_ring_is_settle_true _ hk m).2
    have e1 : knock^[m + 1 + 1] (false, ![false, false, false, false, true, false, false, true]) =
        knock^[m + 1] (knock (false, ![false, false, false, false, true, false, false, true])) :=
      Function.iterate_succ_apply _ _ _
    have e2 : knock^[m + 1] (false, ![false, false, false, false, true, false, false, true]) =
        knock^[m] (knock (false, ![false, false, false, false, true, false, false, true])) :=
      Function.iterate_succ_apply _ _ _
    rw [e1, e2]
    exact h

/-- **7. Control: some unheld ring's knock runs the round back.** One witness: being unheld does not fix the way
(Auditor 155: the statement is existential). -/
theorem control_an_unheld_rings_knock_can_run_the_other_way :
    ∃ z : St, ¬ held z ∧
      (signZ ((knock z).2 3), signZ ((knock z).2 7)) =
        APFOccupant.StripRecord.settle false (signZ (z.2 3), signZ (z.2 7)) :=
  ⟨(false, ![true, false, false, false, false, false, false, true]), by unfold held; decide,
    by unfold knock; decide⟩

end APFOccupant.HeldIsSettledOneWay
