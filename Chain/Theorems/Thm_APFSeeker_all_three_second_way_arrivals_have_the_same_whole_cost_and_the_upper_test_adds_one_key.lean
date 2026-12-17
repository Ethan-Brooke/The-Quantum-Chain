/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_all_three_second_way_arrivals_have_the_same_whole_cost_and_the_upper_test_adds_one_key
title: Seven keys before testing and for the lower route and eight for the upper making and reread
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: Seven keys before testing and for the lower route and eight for the upper making and reread. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThreeSecondWayRoutesThroughTheSameAddress

set_option autoImplicit false

namespace Seeker.Fixed204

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

theorem counts : calibration gTwo sevenKeys = 7 ∧ calibration gTwo eightKeys = 8 := by
  have v : (Sum.inl startKey : Rec gTwo) ∉ otherKeys := by
    rw [otherKeys,Finset.mem_insert]
    exact fun h => h.elim (by decide) (noWay false (0,1) Joint203.spot false)
  have t : (Sum.inl topKey : Rec gTwo) ∉ sevenKeys := by
    rw [sevenKeys,Finset.mem_insert,otherKeys,Finset.mem_insert]
    exact fun h => h.elim (by decide) (fun a => a.elim (by decide) (noWay false (0,2) top true))
  have q := otherPrice.2.2
  change (otherKeys.card : NNReal) = 6 at q
  have k : (sevenKeys.card : NNReal) = 7 := by
    rw [sevenKeys,Finset.card_insert_of_notMem v,Nat.cast_add,q]
    norm_num
  refine ⟨k,?_⟩
  change ((insert (Sum.inl topKey) sevenKeys).card : NNReal) = 8
  rw [Finset.card_insert_of_notMem t,Nat.cast_add,k]
  norm_num

theorem routeCharge (b : Option Bool) :
    charge (between b) = {Sum.inl fifthKey,extra hub} := by
  rcases b with _|(_|_) <;>
    simp [between,short,fifth,sixth,Coupling.three,Word.single,Word.append,writer,charge,
      keptByFragments,keptFrag,TiedGrid.kf,inlE,fifthKey,extra,pairKey]

theorem allCost (b : Option Bool) : charge (whole b) = sevenKeys := by
  have k : charge send = {Sum.inl startKey} := by
    simp [send,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,startKey]
  have u := Shared202.preCost true
  rw [pre,charge_append] at u
  have a : charge pairReads ⊆ otherKeys := u ▸ Finset.subset_union_right
  have l : charge (between b) ⊆ sevenKeys := by
    rw [routeCharge]
    simp [Finset.insert_subset_iff,sevenKeys,otherKeys,fiveKeys]
  rw [whole,charge_append,charge_append,charge_append,loadCost,k,Finset.union_singleton]
  change sevenKeys ∪ charge (between b) ∪ charge pairReads = _
  rw [Finset.union_eq_left.mpr l]
  exact Finset.union_eq_left.mpr (a.trans (Finset.subset_insert _ _))

theorem lastCost (b : Option Bool) :
    charge (downWord b) = sevenKeys ∧ charge (upWord b) = eightKeys := by
  have k : charge upper = {Sum.inl topKey} := by
    simp [upper,short,Word.single,Word.append,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,topKey]
  rw [downWord,upWord,charge_append,charge_append,allCost,lapCost.1,k,Finset.union_singleton,
    Finset.union_singleton]
  exact ⟨Finset.insert_eq_of_mem (by simp [sevenKeys,otherKeys]),rfl⟩

end Seeker.Fixed204
