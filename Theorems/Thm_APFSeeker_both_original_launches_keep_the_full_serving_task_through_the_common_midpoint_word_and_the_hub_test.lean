/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_both_original_launches_keep_the_full_serving_task_through_the_common_midpoint_word_and_the_hub_test
title: The original service and the three full carried tasks hold on the complete positive trial with both budget guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The original service and the three full carried tasks hold on the complete positive trial with both budget guards. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_returned_field_gives_a_fresh_ninth_entry_exactly_when_the_sum_is_nonzero

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

theorem fourthUpdate (C : NNReal) (hr : Respects C) (p : V3) (h : src p)
    (z : Room) (r j k l : TiedGrid.Rc) (F G L M : JField)
    (e : ∀ v, src v →
      (updated (updated (updated (updated (ServingMotion.finish z) r F) j G) k L) l M).1.1
        (pairKey v) = true) :
    servedAt C hr p (updated (updated (updated (updated (ServingMotion.finish z) r F) j G) k L) l M) := by
  exact thirdUpdate C hr p h (updated z r F) j k l G L M e

theorem completeTasks (C : NNReal) (hr : Respects C) (p : V3) (h : src p) :
    servedAt C hr p registered := by
  have e (t : V3) (m : src t) : registered.1.1 (pairKey t) = true := by
    change Function.update (finishAt 96).1.1 outKey true (pairKey t) = true
    rw [Function.update_of_ne (Ne.symm (outNew t)),originalsOn 96 t m]
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact fourthUpdate C hr p h z fifthKey startKey midKey outKey extraField started (returned 96)
    (onlyAtJ hub hub (answerAt 96)) e

theorem paidRecord (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step (whole none) (launch s) (arrival none) ∧
    Executes step combine (arrival none) (finishAt 96) ∧
    (finishAt 96).1.1 outKey = false ∧ registered.1.1 outKey = true ∧
    Executes step detect (finishAt 96) registered ∧
    Executes step (checkResult none) (launch s) registered ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p (arrival none) ∧ servedAt C hr p (finishAt 96) ∧ servedAt C hr p registered) ∧
    charge (checkResult none) = detectedKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε (checkResult none) = 9 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,checkResult none⟩ ↔ 9 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(checkResult none).append w⟩ ↔
      (∃ y, Executes step w registered y) ∧
      calibration gTwo (detectedKeys ∪ charge w) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  have g : Executes step (checkResult none) (launch s) registered :=
    (executes_append step _ _ _ _).mpr ⟨finishAt 96,fullRun none c.1,onHub⟩
  obtain ⟨u,q⟩ := probeCost none
  refine ⟨r,c,arrivalRun none c.1,combined none,outBefore _,outAfter,onHub,g,?_,u,?_,?_,?_⟩
  · intro p h
    exact ⟨Set.mem_singleton _,onSource C hr p h _,allTasks C hr 96 p h,completeTasks C hr p h⟩
  · intro ε
    change ε * calibration gTwo (charge (checkResult none)) = _
    rw [u,q,mul_comm]
  · rw [testClass C hc hr,and_iff_right rfl]
  · intro k w
    simpa only [u] using Seeker.Close124.fitsAfter C _ g w

end Seeker.Joint205
