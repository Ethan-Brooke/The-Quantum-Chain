/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_original_three_key_service_extends_to_four_six_key_arrivals_at_one_receiver
title: The complete original service precedes all four offered settings and the joined reading with the whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: The complete original service precedes all four offered settings and the joined reading with the whole bill. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_filtered_routes_preserve_the_complete_held_tasks_at_all_three_homes
import Theorems.Thm_APFSeeker_each_chosen_filter_adds_one_fresh_address_to_the_shared_five

set_option autoImplicit false

namespace Seeker.Flanks201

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
open Seeker.Clock200

theorem paidSix (a d : Bool) (C : NNReal) (b : Bool) (w : Word Fr gTwo gTwo) (z : Room)
    (go : Executes step w (launch b) z) (budget : charge w = sixKeys a d) :
    Executes step w (launch b) z ∧ charge w = sixKeys a d ∧
    (∀ ε, Seeker.Price086.bill86 ε w = 6 * ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo (launch b) ⟨j,w.append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (sixKeys a d ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨go,budget,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [budget,sixPrice,mul_comm]
  · change ((∃ t, Executes step w (launch b) t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [budget,sixPrice,and_iff_right ⟨_,go⟩]
  · intro j u
    simpa only [budget] using Seeker.Close124.fitsAfter C w go u

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (i j : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial s0 ∧
    Executes step path (launch b) s3 ∧
    Executes step (prefixWord i j) (launch b) (waiting i j) ∧
    Executes step pairReads (waiting i j) (waiting i j) ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (waiting i j) (joined i j) ∧
    (∀ x, step gTwo afterOne (.grid _ (.tick2 (0,0))) x (joined i j) → x = waiting i j) ∧
    Executes step (totalWord i j) (launch b) (finished i j) ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p (waiting i j) ∧ servedAt C hr p (finished i j) ∧
      Seeker.Return.cls C (waiting i j) ≠ (alignTwo C hr p).carrier ∧
      Seeker.Return.cls C (finished i j) ≠ (alignTwo C hr p).carrier) ∧
    (waiting i j).1.2 hub site = low i ∧ (waiting i j).1.2 hub north = high j ∧
    (joined i j).1.2 hub middle = (⟨0,-weight i,weight j,0⟩,⟨0,0,0,0⟩) ∧
    charge (prefixWord i j) = sixKeys i j ∧ charge (totalWord i j) = sixKeys i j ∧
    (∀ ε, Seeker.Price086.bill86 ε (prefixWord i j) = 6 * ε ∧
      Seeker.Price086.bill86 ε (totalWord i j) = 6 * ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,prefixWord i j⟩ ↔ 6 ≤ cap C gTwo) ∧
    (InClass C gTwo (launch b) ⟨gTwo,totalWord i j⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,(prefixWord i j).append u⟩ ↔
      (∃ y, Executes step u (waiting i j) y) ∧ calibration gTwo (sixKeys i j ∪ charge u) ≤ cap C gTwo) ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,(totalWord i j).append u⟩ ↔
      (∃ y, Executes step u (finished i j) y) ∧ calibration gTwo (sixKeys i j ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr b
  obtain ⟨a,k,z⟩ := runBoth c.1 i j
  obtain ⟨_,_,u,ad,t⟩ := paidSix i j C b _ _ a (preCost i j)
  obtain ⟨_,_,v,bd,s⟩ := paidSix i j C b _ _ z (totalCost i j)
  exact ⟨r,c,pathRuns c.1,a,repeatReads i j,k,fun _ h => afterTick h k,z,
    fun p h => stillHeld C hr p h i j,(values i j).1,(values i j).2,joins i j,
    preCost i j,totalCost i j,fun ε => ⟨u ε,v ε⟩,ad,bd,t,s⟩

end Seeker.Flanks201
