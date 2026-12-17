/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_returned_field_gives_a_fresh_ninth_entry_exactly_when_the_sum_is_nonzero
title: The same positive offer at the original hub reads the returned sum at a fresh ninth key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The same positive offer at the original hub reads the returned sum at a fresh ninth key. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_two_steps_in_each_way_send_the_difference_back_to_the_hub
import Theorems.Thm_APFSeeker_the_midpoint_pair_word_keeps_the_original_three_tasks_at_eight_keys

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

theorem outNew (p : V3) : outKey ≠ pairKey p := by intro e; nomatch e

theorem outFresh : (Sum.inl outKey : Rec gTwo) ∉ throughKeys := by
  rw [throughKeys,Finset.mem_insert,sevenKeys,Finset.mem_insert,otherKeys,Finset.mem_insert]
  rintro (e|e|e|e)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  obtain ⟨p,h⟩ := oldEntries e
  exact outNew p h

theorem probeCost (b : Option Bool) :
    charge (checkResult b) = detectedKeys ∧ calibration gTwo detectedKeys = 9 := by
  have k : charge detect = {Sum.inl outKey} := by
    simp [detect,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,outKey]
  rw [checkResult,charge_append,(throughCost b).1,k,Finset.union_singleton]
  refine ⟨rfl,?_⟩
  have u : (throughKeys.card : NNReal) = 8 := (throughCost b).2
  change ((insert (Sum.inl outKey) throughKeys).card : NNReal) = 9
  rw [Finset.card_insert_of_notMem outFresh,Nat.cast_add,u]
  norm_num

theorem outBefore (v : ℤ) : (finishAt v).1.1 outKey = false := by
  change Function.update (Function.update (Function.update s3.1.1 fifthKey true)
    startKey true) midKey true outKey = false
  rw [Function.update_of_ne (show outKey ≠ midKey by decide),
    Function.update_of_ne (show outKey ≠ startKey by decide),
    Function.update_of_ne (show outKey ≠ fifthKey by decide)]
  change Function.update (Function.update (Function.update s0.1.1 (pairKey hub) true)
    (pairKey north) true) (pairKey hub) true outKey = false
  rw [Function.update_of_ne (outNew hub),Function.update_of_ne (outNew north),
    Function.update_of_ne (outNew hub)]
  change decide (outKey = pairKey site) = false
  exact decide_eq_false (outNew site)

theorem outAfter : registered.1.1 outKey = true := by
  change Function.update (finishAt 96).1.1 outKey true outKey = true
  exact Function.update_self ..

theorem onHub : Executes step detect (finishAt 96) registered := by
  have live : gainPair true (returned 96 hub hub) ≠ zeroJ := (signalIff none).mpr rfl
  have eq : madePairF hub true (returned 96) = onlyAtJ hub hub (answerAt 96) := by
    have q : returned 96 hub hub = answerAt 96 := (returnedSquare none).1
    rw [madePairF,q]
    rfl
  have a : step gTwo gTwo (.grid _ (.mkPair (0,0) hub true)) (finishAt 96) registered :=
    ⟨live,Prod.ext (Prod.ext rfl eq.symm) rfl⟩
  exact ⟨_,a,_,⟨outAfter,rfl⟩,rfl⟩

theorem detectIff (b : Option Bool) :
    (∃ y, Executes step detect (finishAt (near b)) y) ↔ b = none := by
  constructor
  · rintro ⟨_,_,⟨run,_⟩,_⟩
    exact (signalIff b).mp run
  · rintro rfl; exact ⟨_,onHub⟩

theorem testClass (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,checkResult b⟩ ↔ b = none ∧ 9 ≤ cap C gTwo := by
  have a := fullRun b (exactOriginal C hc hr s).2.1.1
  obtain ⟨u,q⟩ := probeCost b
  rw [checkResult,charge_append] at u
  rw [checkResult,Seeker.Close124.fitsAfter C _ a,detectIff,u,q]

theorem difference (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,checkResult b⟩ ↔
    (fromO (wave b)).1.2 + (fromN (wave b)).1.1 ≠ 0 ∧ 9 ≤ cap C gTwo := by
  rw [testClass C hc hr,← fromInputs,testIff]

end Seeker.Joint205
