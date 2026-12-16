/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_whole_history_and_the_distinguishing_continuation_use_exactly_seven_addresses
title: All four whole histories and the common test have the same seven-key union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: All four whole histories and the common test have the same seven-key union. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_second_way_making_loses_the_arrivals_under_both_first_way_timings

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

theorem price : calibration gTwo spent = 7 := by
  have v : (Sum.inl key : Rec gTwo) ∉ otherKeys := by
    rw [otherKeys,Finset.mem_insert]
    exact fun h => h.elim (by decide) (noWay true (1,0) spot false)
  have q := otherPrice.2.2
  change (otherKeys.card : NNReal) = 6 at q
  change ((insert (Sum.inl key) otherKeys).card : NNReal) = 7
  rw [Finset.card_insert_of_notMem v,Nat.cast_add,q]
  norm_num

theorem offerCost (e : Bool) : charge (offer e) = {Sum.inl key} := by
  have p : charge pulse = {Sum.inl key} := by
    simp [pulse,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,key]
  have t : charge twice = ∅ := by rw [twice,charge_append,free.1,Finset.empty_union]
  cases e <;> simp [offer,charge_append,p,t]

theorem beforeCost (e b : Bool) : charge (beforeJoin e b) = spent := by
  have r : charge pairReads ⊆ otherKeys := by
    have h := Shared202.preCost b
    rw [pre,charge_append] at h
    exact h ▸ Finset.subset_union_right
  rw [beforeJoin,charge_append,charge_append,Shared202.preCost,offerCost,
      Finset.union_singleton,Finset.union_eq_left.mpr (r.trans (Finset.subset_insert _ _))]
  rfl

theorem routeCost (e b : Bool) : charge (route e b) = spent := by
  rw [route,charge_append,beforeCost,Shared202.lapCost.1,Finset.union_singleton]
  exact Finset.insert_eq_of_mem (by simp [spent,otherKeys])

theorem probeCost : charge probe = {extra north} := by
  rw [probe,charge_append,free.2.1,Finset.empty_union]
  simp [checkAt,writer,Word.single,Word.append,charge,keptByFragments,keptFrag,TiedGrid.kf,
    inlE,extra,pairKey]

theorem testedCost (e b : Bool) : charge (tested e b) = spent := by
  rw [tested,charge_append,routeCost,probeCost,Finset.union_singleton]
  exact Finset.insert_eq_of_mem (by simp [spent,otherKeys,fiveKeys])

theorem seven (C : NNReal) (s : Bool) {w : Word Fr gTwo gTwo} {x : Room}
    (g : Executes step w (launch s) x) (h : charge w = spent) :
    (∀ ε, Seeker.Price086.bill86 ε w = 7 * ε) ∧
    (InClass C gTwo (launch s) ⟨gTwo,w⟩ ↔ 7 ≤ cap C gTwo) ∧
    (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,w.append u⟩ ↔
      (∃ y, Executes step u x y) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [h,price,mul_comm]
  · change ((∃ y, Executes step w (launch s) y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [h,price,and_iff_right ⟨_,g⟩]
  · intro k u
    simpa only [h] using Seeker.Close124.fitsAfter C _ g u

end Seeker.Joint203
