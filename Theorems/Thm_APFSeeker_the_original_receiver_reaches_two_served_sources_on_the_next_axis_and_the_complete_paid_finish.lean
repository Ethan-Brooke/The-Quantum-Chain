/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_original_receiver_reaches_two_served_sources_on_the_next_axis_and_the_complete_paid_finish
title: Both original home readings precede a joint y tick on one paid continuation with all three full tasks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Both original home readings precede a joint y tick on one paid continuation with all three full tasks. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_home_tasks_are_all_met_at_the_cut_and_after_the_closing_lap
import Theorems.Thm_APFSeeker_the_two_served_sites_supply_both_parts_of_the_next_tick_on_its_actual_axis
import Theorems.Thm_APFSeeker_the_full_diagonal_history_and_its_two_rereads_use_five_addresses
import Theorems.Thm_APFSeeker_the_whole_receiver_after_a_second_way_tick_determines_all_its_prior_members

set_option autoImplicit false

namespace Seeker.Clock200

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

theorem paid (C : NNReal) (b : Bool) (w : Word Fr gTwo gTwo) (z : Room)
    (go : Executes step w (launch b) z) (budget : charge w = fiveKeys) :
    Executes step w (launch b) z ∧ charge w = fiveKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε w = 5 * ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo (launch b) ⟨j,w.append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (fiveKeys ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨go,budget,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [budget,price,mul_comm]
  · change ((∃ t, Executes step w (launch b) t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [budget,price,and_iff_right ⟨_,go⟩]
  · intro j u
    simpa only [budget] using Seeker.Close124.fitsAfter C w go u

theorem reached (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial s0 ∧
    Executes step untilCut (launch b) cut ∧ Executes step pairReads cut cut ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) cut nextRoom ∧
    (∀ x, step gTwo afterOne (.grid _ (.tick2 (0,0))) x nextRoom → x = cut) ∧
    Executes step allDone (launch b) close ∧
    (∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
      servedAt C hr p cut ∧ servedAt C hr p close ∧
      Seeker.Return.cls C cut ≠ (alignTwo C hr p).carrier ∧
      Seeker.Return.cls C close ≠ (alignTwo C hr p).carrier) ∧
    (nextRoom.1.2 hub middle).1 = ⟨0,-40,40,0⟩ ∧
    charge untilCut = fiveKeys ∧ charge allDone = fiveKeys ∧
    (∀ ε, Seeker.Price086.bill86 ε untilCut = 5 * ε ∧
      Seeker.Price086.bill86 ε allDone = 5 * ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,untilCut⟩ ↔ 5 ≤ cap C gTwo) ∧
    (InClass C gTwo (launch b) ⟨gTwo,allDone⟩ ↔ 5 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo (launch b) ⟨j,untilCut.append u⟩ ↔
      (∃ y, Executes step u cut y) ∧ calibration gTwo (fiveKeys ∪ charge u) ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo (launch b) ⟨j,allDone.append u⟩ ↔
      (∃ y, Executes step u close y) ∧ calibration gTwo (fiveKeys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨r,c,_⟩ := exactOriginal C hc hr b
  have a := toCut c.1
  have z : Executes step allDone (launch b) close :=
    (executes_append step untilCut Coupling.three _ _).mpr ⟨cut,a,closing.2⟩
  obtain ⟨_,_,u,ad,t⟩ := paid C b untilCut cut a atCutCost
  obtain ⟨_,_,v,bd,s⟩ := paid C b allDone close z doneCost
  exact ⟨r,c,a,preReads,closing.1,fun _ h => afterTick h closing.1,z,holds C hr,
    congrArg Prod.fst gathers.2.2.1,atCutCost,doneCost,fun ε => ⟨u ε,v ε⟩,ad,bd,t,s⟩

end Seeker.Clock200
