/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_midpoint_pair_word_keeps_the_original_three_tasks_at_eight_keys
title: The full carried tasks persist through the aligned common finish and the complete history has eight keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The full carried tasks persist through the aligned common finish and the complete history has eight keys. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_single_midpoint_pair_making_keeps_both_terms_and_returns_the_clocks_to_zero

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

theorem newPair (p : V3) : midKey ≠ pairKey p := by intro h; nomatch h

theorem midFresh : (Sum.inl midKey : Rec gTwo) ∉ sevenKeys := by
  rw [sevenKeys,Finset.mem_insert,otherKeys,Finset.mem_insert]
  rintro (e|e|e)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  obtain ⟨p,h⟩ := oldEntries e
  exact newPair p h

theorem throughCost (b : Option Bool) :
    charge (collect b) = throughKeys ∧ calibration gTwo throughKeys = 8 := by
  have k : charge combine = {Sum.inl midKey} := by
    simp [combine,lineIn,lineOut,jointWrite,Word.single,Word.append,charge,keptByFragments,
      keptFrag,TiedGrid.kf,inlE,midKey]
  rw [collect,charge_append,allCost,k,Finset.union_singleton]
  refine ⟨rfl,?_⟩
  have u : (sevenKeys.card : NNReal) = 7 := counts.1
  change ((insert (Sum.inl midKey) sevenKeys).card : NNReal) = 8
  rw [Finset.card_insert_of_notMem midFresh,Nat.cast_add,u]
  norm_num

theorem originalsOn (v : ℤ) (p : V3) (h : src p) : (finishAt v).1.1 (pairKey p) = true := by
  change Function.update source.1.1 midKey true (pairKey p) = true
  rw [Function.update_of_ne (Ne.symm (newPair p)),pairPaid p h]

theorem allTasks (C : NNReal) (hr : Respects C) (v : ℤ) (p : V3) (h : src p) :
    servedAt C hr p (finishAt v) := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact thirdUpdate C hr p h z fifthKey startKey midKey extraField started (returned v) (originalsOn v)

theorem keptTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step (whole b) (launch s) (arrival b) ∧
    Executes step combine (arrival b) (finishAt (near b)) ∧
    Executes step (collect b) (launch s) (finishAt (near b)) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p (arrival b) ∧ servedAt C hr p (finishAt (near b))) ∧
    charge (collect b) = throughKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε (collect b) = 8 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,collect b⟩ ↔ 8 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (w : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,(collect b).append w⟩ ↔
      (∃ y, Executes step w (finishAt (near b)) y) ∧
      calibration gTwo (throughKeys ∪ charge w) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  obtain ⟨u,q⟩ := throughCost b
  have e := fullRun b c.1
  refine ⟨r,c,arrivalRun b c.1,combined b,e,?_,u,?_,?_,?_⟩
  · intro p h
    exact ⟨Set.mem_singleton _,onSource C hr p h _,allTasks C hr _ p h⟩
  · intro ε
    change ε * calibration gTwo (charge (collect b)) = _
    rw [u,q,mul_comm]
  · change ((∃ y, Executes step (collect b) (launch s) y) ∧
      calibration gTwo (charge (collect b)) ≤ _) ↔ _
    rw [u,q,and_iff_right ⟨_,e⟩]
  · intro k w
    simpa only [u] using Seeker.Close124.fitsAfter C _ e w

end Seeker.Joint205
