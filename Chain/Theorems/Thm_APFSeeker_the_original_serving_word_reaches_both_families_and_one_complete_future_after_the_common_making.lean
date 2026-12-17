/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_original_serving_word_reaches_both_families_and_one_complete_future_after_the_common_making
title: The same trial has two possible relay families with the same book and mark memory and one full future after making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: The same trial has two possible relay families with the same book and mark memory and one full future after making. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_equal_book_and_common_room_histories_all_use_the_same_six_keys
import Theorems.Thm_APFSeeker_the_three_served_tasks_and_both_home_reads_persist_at_the_equal_book_cuts

set_option autoImplicit false

namespace Seeker.Shared202

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200 Seeker.Flanks201

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s b : Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    Executes step reload (launch s) ready ∧ Executes step (branch b) ready (flank b) ∧
    Executes step pairReads (flank b) (flank b) ∧
    Executes step (pre b) (launch s) (flank b) ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (flank b) (meet b) ∧
    ((meet b).1.2 hub middle).1 =
      APFSib.Undoing.famSum [(members (field b)).1,(members (field b)).2] ∧
    Executes step (together b) (launch s) common ∧
    Executes step (apart b) (launch s) (readEnd b) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p ready ∧ servedAt C hr p (flank b) ∧
      servedAt C hr p (readEnd b) ∧ servedAt C hr p common) ∧
    charge (together b) = otherKeys ∧ charge (apart b) = otherKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε (together b) = 6 * ε ∧
      Seeker.Price086.bill86 ε (apart b) = 6 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,together b⟩ ↔ 6 ≤ cap C gTwo) ∧
    (InClass C gTwo (launch s) ⟨gTwo,apart b⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch s) ⟨g,(together b).append u⟩ ↔
      (∃ y, Executes step u common y) ∧ calibration gTwo (otherKeys ∪ charge u) ≤ cap C gTwo) ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch s) ⟨g,(apart b).append u⟩ ↔
      (∃ y, Executes step u (readEnd b) y) ∧ calibration gTwo (otherKeys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr s
  obtain ⟨a,d⟩ := baseRuns b c.1
  obtain ⟨_,k,p,h,w⟩ := paidOther C s _ _ a (bothCosts b).1
  obtain ⟨_,l,q,v,y⟩ := paidOther C s _ _ d (bothCosts b).2
  exact ⟨r,c,initial c.1,flight b,reads b,before b c.1,onAxis b,(sum b).2,a,d,
    comparison C hr b,k,l,fun ε => ⟨p ε,q ε⟩,h,v,w,y⟩

theorem sameFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool)
    {g : Ctx} (w : Word Fr gTwo g) :
    (InClass C gTwo (launch s) ⟨g,(together true).append w⟩ ↔
      InClass C gTwo (launch s) ⟨g,(together false).append w⟩) := by
  have e := (exactOriginal C hc hr s).2.1.1
  have a := Seeker.Close124.fitsAfter C _ (baseRuns true e).1 w
  have b := Seeker.Close124.fitsAfter C _ (baseRuns false e).1 w
  rw [(bothCosts true).1] at a
  rw [(bothCosts false).1] at b
  exact a.trans b.symm

end Seeker.Shared202
