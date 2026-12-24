/-
name: APFSeeker_For_a_ring_with_a_history_of_safe_crossings_and_a_waiting_input_gate_one_question_after_two_orders_tells_whether_two_opposite_starts_stay_apart_for_all_delays
title: For a ring with a history of safe crossings and a waiting input gate, one question after two orders tells whether two opposite starts stay apart for all delays
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. forecast_ready, joint_test: the opposite start need not be prepared.
 2. early_cut, interruption: after one change the crossing is allowed by the service and fails the test.
note: The service itself does not ask for the test. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_OneCrossingAndOneRound
import Theorems.Thm_APFSeeker_If_the_two_orders_agree_at_gate_three_they_agree_in_every_later_word_at_every_length_whole_bills_included
import Theorems.Thm_APFSEO_If_two_held_distinctions_that_re_enter_and_start_opposed_can_still_be_told_after_each_of_the_two_orders_then_the_crossing_passes
import Definitions.Def_APFSeeker_TwoWordsWithTheSamePaidFutures
import Definitions.Def_APFSEO_ReadingAPairOfDistinctionsAfterEachOfTheTwoOrders

set_option autoImplicit false

namespace Blank362

open CausalOrder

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

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open PhaseRetention (Motion uptake permits recoverable histories wakes)

/-- A receiving input gate rules out the one pending node at which
    immediate recrossing is otherwise possible. No progress flag is supplied. -/
theorem forecast_ready {u y : St} {n : ℕ} (h : Motion u n y) (a : uptake y) :
    Follow true y (knock^[n] u) := by
  obtain ⟨_,g⟩ := (histories _ _ _).mp h
  have f := forecast g
  generalize knock^[n] u = z at f ⊢
  cases f with
  | rest r => exact Follow.rest r
  | normal r k => exact Follow.normal r k
  | pendingStep b i e _ =>
    refine Follow.pendingStep b i e (fun _ hi => ?_)
    subst i
    have impossible : ¬uptake (true,node b 0) := by cases b <;> decide
    exact impossible a

/-- From a single pre-crossing cut, compare the two actual paid questions.
    No counterpart is needed to state the test. Recovery across both origins
    remains the mathematical property proved by APF SEO. -/
theorem joint_test (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {u : St} {n : ℕ} (h : Motion u n (bank s.2 1)) (a : uptake (bank s.2 1)) :
    let y := CompletionStudy.flip (bank s.2 1)
    let d := answer C x (branch w false) ↔ answer C x (branch w true)
    (d ↔ sameFutures C x (branch w false) (branch w true)) ∧
    (d ↔ Settles y) ∧ (d ↔ permits (bank s.2 1)) ∧ (d ↔ recoverable y) := by
  have f := forecast_ready h a
  have r := (paid_test p h0 f).trans (and_iff_right (wakes a))
  have t := (PhaseRetention.two_probes f).trans (and_iff_right (wakes a))
  have e := r.symm.trans (t.trans (and_iff_right a).symm)
  exact ⟨(complete p h0 f).symm,r.symm,e,e.trans (PhaseRetention.all_delays h a)⟩

theorem early_cut (p : paid C hr x w s) :
    let t := actW s early
    Active C hr x (w.append (appendW early)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = pulse 1 (bank s.2 1) := by
  refine ⟨(all_prefixes (start_active p) early).2,?_,?_⟩
  · exact bank_list (start_active p) 1 0 [true,false]
  · exact bank_list (start_active p) 1 1 [true,false]

theorem interruption (p : paid C hr x w s) :
    let t := actW s early
    let v := w.append (appendW early)
    let u := bank s.2 1
    Active C hr x v t ∧ held (bank t.2 0) ∧ Motion u 1 (bank t.2 1) ∧
    uptake (bank t.2 1) ∧
    (∀ b, paid C hr x (branch v b) (actW t (offered b))) ∧
    ¬ (answer C x (branch v false) ↔ answer C x (branch v true)) ∧
    ¬sameFutures C x (branch v false) (branch v true) := by
  intro t v u
  obtain ⟨g,l,r⟩ := early_cut p
  have h0 : held (bank t.2 0) := by rw [l]; exact p.2.2.1.2.2 0
  have hu : held u := p.2.2.1.2.2 1
  have m : Motion u 1 (bank t.2 1) := by
    rw [r]
    exact (histories _ _ _).mpr ⟨_,gate_run (History.start hu) hu 1 (by decide)⟩
  have a : uptake (bank t.2 1) := by
    rw [r]
    change uptake (pulse 1 u)
    have any (z : St) (hz : held z) : uptake (pulse 1 z) := by
      rcases OwnMotion.four z hz with rfl|rfl|rfl|rfl <;> decide
    exact any u hu
  have e := joint_test g h0 m a
  have no : ¬ (answer C x (branch v false) ↔ answer C x (branch v true)) := by
    intro d
    have bad := e.2.1.mp d
    rw [r] at bad
    exact excludes _ bad (ordinary_loop u hu 1 (Or.inl rfl))
  exact ⟨g,h0,m,a,fun b => (available g h0 (forecast_ready m a) b).2.2.1,no,
    fun eq => no (e.1.mpr eq)⟩

end Blank362
