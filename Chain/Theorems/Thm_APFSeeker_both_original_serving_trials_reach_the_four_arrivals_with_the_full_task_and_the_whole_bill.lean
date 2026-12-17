/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_both_original_serving_trials_reach_the_four_arrivals_with_the_full_task_and_the_whole_bill
title: Both original launches reach each joint answer with all three full tasks and seven keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Both original launches reach each joint answer with all three full tasks and seven keys. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_whole_receiver_and_the_joint_number_have_the_same_equalities_on_the_four_trials
import Theorems.Thm_APFSeeker_one_original_north_writer_tests_the_joint_answer_after_the_arrivals_are_lost
import Theorems.Thm_APFSeeker_the_whole_history_and_the_distinguishing_continuation_use_exactly_seven_addresses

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

theorem served (C : NNReal) (hr : Respects C) (e b : Bool) (p : V3) (h : src p) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p (entry e b) ∧ servedAt C hr p (finish e) ∧ servedAt C hr p northEnd :=
  ⟨Set.mem_singleton _,task C hr p h _,task C hr p h _,task C hr p h _⟩

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s e b : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step (pre b) (launch s) (flank b) ∧
    Executes step (offer e) (flank b) (entry e b) ∧
    Executes step pairReads (entry e b) (entry e b) ∧
    Executes step (beforeJoin e b) (launch s) (entry e b) ∧
    (entry e b).1.2 site site ≠ zeroJ ∧ (entry e b).1.2 site north ≠ zeroJ ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (entry e b) (joining e b) ∧
    answer e b = jointValue e ∧
    Executes step makeLap (entry e b) (finish e) ∧
    Executes step (route e b) (launch s) (finish e) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p (entry e b) ∧ servedAt C hr p (finish e)) ∧
    charge (route e b) = spent ∧
    (∀ ε, Seeker.Price086.bill86 ε (route e b) = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,route e b⟩ ↔ 7 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(route e b).append w⟩ ↔
      (∃ y, Executes step w (finish e) y) ∧ calibration gTwo (spent ∪ charge w) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  have run := routeRun e b c.1
  have a : Executes step (offer e) (flank b) (entry e b) := by
    unfold flank
    rw [factor b]
    exact runOffer e b
  refine ⟨r,c,before b c.1,a,paidReads _,arrivals e b c.1,(bothPlaces e b).1,
    (bothPlaces e b).2,joinStep e b,twoValues e b,erase e b,run,?_,routeCost e b,
    seven C s run (routeCost e b)⟩
  intro p h
  obtain ⟨m,x,y,_⟩ := served C hr e b p h
  exact ⟨m,x,y⟩

end Seeker.Joint203
