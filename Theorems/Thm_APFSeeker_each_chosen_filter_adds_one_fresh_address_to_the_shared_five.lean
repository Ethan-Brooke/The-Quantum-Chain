/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_each_chosen_filter_adds_one_fresh_address_to_the_shared_five
title: Each filtered history adds exactly one fresh key to the five paid by the original path
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Each filtered history adds exactly one fresh key to the five paid by the original path. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_marks_and_coupled_turns_cannot_separate_two_contributions_on_the_five_original_keys
import Definitions.Def_APFSeeker_FourSingleWayMakesDuringTheSameNineTicksAndTheClosingLap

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

theorem pathPrice : charge path = fiveKeys := by
  rw [path,charge_append,charge_append,charge_append,serviceCharge,serviceCharge,Coupling.cost.2.1,fiveKeys]
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl]
  simp only [ServingMotion.original_records,Finset.map_singleton]
  ext r
  simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
  simp only [extra,pairKey,inlE,Function.Embedding.coeFn_mk]
  tauto

theorem newAddr (a b : Bool) : (Sum.inl (addr a b) : Rec gTwo) ∉ fiveKeys := by
  unfold addr
  split <;> exact noWay _ _ _ _

theorem routeCost (a b : Bool) : charge (route a b) = {Sum.inl (addr a b)} := by
  unfold route addr
  split <;> simp [early,late,short,long,Coupling.motion,Coupling.three,Word.single,Word.append,charge,
    keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem routePrice (a b : Bool) : charge (path.append (route a b)) = sixKeys a b := by
  rw [charge_append,pathPrice,routeCost,Finset.union_singleton]
  rfl

theorem preCost (a b : Bool) : charge (prefixWord a b) = sixKeys a b := by
  have old := atCutCost
  rw [untilCut,charge_append,charge_append,free.2.2.1,Finset.union_empty,pathPrice] at old
  have sub := Finset.union_eq_left.mp old
  rw [prefixWord,charge_append,routePrice]
  exact Finset.union_eq_left.mpr (fun _ j => Finset.mem_insert_of_mem (sub j))

theorem totalCost (a b : Bool) : charge (totalWord a b) = sixKeys a b := by
  rw [totalWord,charge_append,preCost,free.2.1,Finset.union_empty]

theorem sixPrice (a b : Bool) : calibration gTwo (sixKeys a b) = 6 := by
  have five := price
  change (fiveKeys.card : NNReal) = 5 at five
  change ((insert (Sum.inl (addr a b)) fiveKeys).card : NNReal) = 6
  rw [Finset.card_insert_of_notMem (newAddr a b),Nat.cast_add,five]
  norm_num

end Seeker.Flanks201
