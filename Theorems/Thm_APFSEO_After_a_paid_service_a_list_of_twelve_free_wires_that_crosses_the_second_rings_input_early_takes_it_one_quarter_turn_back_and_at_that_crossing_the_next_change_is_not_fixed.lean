/-
name: APFSEO_After_a_paid_service_a_list_of_twelve_free_wires_that_crosses_the_second_rings_input_early_takes_it_one_quarter_turn_back_and_at_that_crossing_the_next_change_is_not_fixed
title: After a paid service a list of twelve free wires that crosses the second rings input early takes it one quarter turn back, and at that crossing the next change is not fixed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. interrupted: from every settled start, first settled at the twelfth, and with more than one gate open at the fourth.
 2. each_cut, reverse_return: on the service, the first ring still.
 3. early_choice, raw_feedback: both a round and a crossing are allowed at that cut.
note: So the service itself does not shut out a crossing that comes too early. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheListOfTwelveMovesWithTwoEarlyCrossings
import Theorems.Thm_APFSEO_After_a_paid_service_every_list_of_guarded_wires_runs_with_no_new_charge_and_the_task_kept_at_each_cut_and_the_service_is_paid_in_full_when_both_rings_are_settled
import Definitions.Def_APFSEO_AServiceThatIsLiveAndListsOfGuardedWiresAfterIt

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper1.Continuation APFOne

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

open ReentryStudy OwnMotion ServedStudy

open APFPaper5.K1.SideAndRing (knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem interrupted (z : APFPaper5.K1.SideAndRing.St) (hz : held z) :
    trace z interruption = knock (knock (knock z)) ∧
    (∀ k : Fin 12, held (trace z (interruption.take (k.val+1))) ↔ k.val = 11) ∧
    ¬ single (trace z (interruption.take 4)) ∧
    ¬ held (trace z (interruption.take 4)) := by
  rcases OwnMotion.four z hz with rfl|rfl|rfl|rfl <;> decide +kernel

/-- The raw feedback wire itself is admissible even when the ring is in
    flight. Its standalone support need not vanish. -/
theorem raw_feedback (p : Active C hr x w s) (i : Fin 2) :
    Active C hr x (w.append (wireAt (feedbackAt i))) (runAt (feedbackAt i) s) ∧
    bank (runAt (feedbackAt i) s).2 i = flip (bank s.2 i) := by
  have e : (runAt (feedbackAt i) s).2.1 = s.2.1 := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have h : lit (runAt (feedbackAt i) s).2 = true := by rw [ReentryStudy.lit,e]; exact p.2
  have a := (Bool.and_eq_true _ _).mp h
  refine ⟨⟨applyWire p.1 _ ?_,h⟩,?_⟩
  · intro j
    fin_cases j
    · exact a.1
    · exact a.2
  · exact (feedback_reads s.2 i i).trans (if_pos rfl)

theorem each_cut (p : paid C hr x w s) (k : Fin 12) :
    let l := prefixW (k.val+1)
    let u := actW s l
    Executes step (appendW l) s u ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) u ∧
    (paid C hr x (w.append (appendW l)) u ↔ k.val = 11) := by
  have t := start_active p
  let l := prefixW (k.val+1)
  obtain ⟨e,a⟩ := all_prefixes t l
  refine ⟨e,suffix_empty l,a,?_⟩
  have r : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  rw [paid_iff a]
  change (held (bank (actW s l).2 0) ∧ held (bank (actW s l).2 1)) ↔ _
  unfold l prefixW
  rw [bank_list t,bank_list t]
  exact and_iff_right r |>.trans ((interrupted _ b).2.1 k)

theorem reverse_return (p : paid C hr x w s) :
    let l := prefixW 12
    let u := actW s l
    paid C hr x (w.append (appendW l)) u ∧
    bank u.2 0 = bank s.2 0 ∧ bank u.2 1 = knock (knock (knock (bank s.2 1))) := by
  have a := (each_cut p ⟨11,by decide⟩).2.2.2.mpr rfl
  have t := start_active p
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  exact ⟨a,bank_list t 1 0 interruption,(bank_list t 1 1 interruption).trans (interrupted _ b).1⟩

/-- Expose the choice immediately after two updates. Both possible next
    actions preserve the original task. Only feedback produces a fork. -/
theorem early_choice (p : paid C hr x w s) :
    let l := prefixW 3
    let u := actW s l
    let v := w.append (appendW l)
    ¬ held (bank u.2 1) ∧
    Active C hr x (v.append (wireAt (feedbackAt 1))) (runAt (feedbackAt 1) u) ∧
    ¬ uniqueResponse (bank (runAt (feedbackAt 1) u).2 1) ∧
    Active C hr x (v.append (wireAt (gate (refreshAt 1)))) (runAt (gate (refreshAt 1)) u) ∧
    uniqueResponse (bank (runAt (gate (refreshAt 1)) u).2 1) := by
  have t := start_active p
  have h := (all_prefixes t (prefixW 3)).2
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  have m : bank (actW s (prefixW 3)).2 1 = pulse 2 (bank s.2 1) :=
    bank_list t 1 1 [true,false,false]
  obtain ⟨a,e⟩ := raw_feedback h 1
  refine ⟨?_,a,?_,one_active h (refreshAt 1),?_⟩
  · rw [m]
    exact before_rest _ b 2 (by decide)
  · rw [e,m,crossing_test _ (in_flight _ b 2 (by decide)).1]
    exact before_rest _ b 2 (by decide)
  · have r : bank (runAt (gate (refreshAt 1)) (actW s (prefixW 3))).2 1 =
        refresh (bank (actW s (prefixW 3)).2 1) := bank_step _ h.2 1 1 false
    rw [r,m,response_iff]
    exact one_enabled _ b 3 (by decide)

end CompletionStudy
