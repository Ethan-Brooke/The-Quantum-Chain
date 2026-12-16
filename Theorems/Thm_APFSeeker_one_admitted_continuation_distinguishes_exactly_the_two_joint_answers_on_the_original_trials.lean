/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_one_admitted_continuation_distinguishes_exactly_the_two_joint_answers_on_the_original_trials
title: One charged continuation distinguishes exactly the surviving answers on the original four histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: One charged continuation distinguishes exactly the surviving answers on the original four histories. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_original_serving_trials_reach_the_four_arrivals_with_the_full_task_and_the_whole_bill

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

theorem yes {s : Bool} (b : Bool) (h : Executes step Coupling.trial (launch s) s0) :
    Executes step (tested true b) (launch s) northEnd :=
  (executes_append step _ _ _ _).mpr ⟨_,routeRun true b h,northGuard.1⟩

theorem affirmative (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s b : Bool) :
    Executes step (tested true b) (launch s) northEnd ∧
    (∀ p, src p → servedAt C hr p northEnd) ∧ charge (tested true b) = spent ∧
    (∀ ε, Seeker.Price086.bill86 ε (tested true b) = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,tested true b⟩ ↔ 7 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(tested true b).append w⟩ ↔
      (∃ y, Executes step w northEnd y) ∧ calibration gTwo (spent ∪ charge w) ≤ cap C gTwo) := by
  have h := yes b (exactOriginal C hc hr s).2.1.1
  exact ⟨h,fun p g => (served C hr true b p g).2.2.2,testedCost true b,seven C s h (testedCost true b)⟩

theorem detects (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s e b : Bool) :
    InClass C gTwo (launch s) ⟨gTwo,tested e b⟩ ↔
      (answer e b).1 ≠ blank ∧ 7 ≤ cap C gTwo := by
  rw [tag]
  cases e
  · have h := routeRun false b (exactOriginal C hc hr s).2.1.1
    constructor
    · intro a
      obtain ⟨⟨y,u⟩,_⟩ := (Seeker.Close124.fitsAfter C _ h probe).mp a
      exact (northGuard.2 y u).elim
    · rintro ⟨a,_⟩; contradiction
  · rw [and_iff_right rfl]
    exact (affirmative C hc hr s b).2.2.2.2.1

theorem profiles (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s e b d a : Bool)
    (capable : 7 ≤ cap C gTwo) :
    (∀ {k : Ctx} (w : Word Fr gTwo k),
      InClass C gTwo (launch s) ⟨k,(route e b).append w⟩ ↔
      InClass C gTwo (launch s) ⟨k,(route d a).append w⟩) ↔ answer e b = answer d a := by
  constructor
  · intro h
    have j : InClass C gTwo (launch s) ⟨gTwo,tested e b⟩ ↔
        InClass C gTwo (launch s) ⟨gTwo,tested d a⟩ := h probe
    rw [detects C hc hr,detects C hc hr,tag,tag,and_iff_left capable,and_iff_left capable] at j
    rw [answerIff]
    revert j
    cases e <;> cases d <;> decide
  · intro eq k w
    have h := (exactOriginal C hc hr s).2.1.1
    have p := Seeker.Close124.fitsAfter C _ (routeRun e b h) w
    have q := Seeker.Close124.fitsAfter C _ (routeRun d a h) w
    rw [routeCost,(whole e b d a).mpr eq] at p
    rw [routeCost] at q
    exact p.trans q.symm

end Seeker.Joint203
