/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_equal_book_and_common_room_histories_all_use_the_same_six_keys
title: Both preparations and both endings have the same union of six addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: Both preparations and both endings have the same union of six addresses. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRelayFamiliesWithOneBookAndTheMakingAfterTheyMeet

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

theorem includesH : extra hub ∈ otherKeys := by
  simp [otherKeys,fiveKeys]

theorem loadCost : charge reload = otherKeys := by
  have k : charge (.single (writer hub)) = {extra hub} := by
    simp [writer,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,extra,pairKey]
  rw [reload,charge_append,otherPrice.2.1,k,Finset.union_singleton]
  exact Finset.insert_eq_of_mem includesH

theorem branchCost (b : Bool) : charge (branch b) ⊆ otherKeys := by
  cases b
  · have k : charge (branch false) = {extra hub} := by
      simp [branch,Coupling.motion,Coupling.three,Word.append,writer,charge,
        keptByFragments,keptFrag,TiedGrid.kf,inlE,extra,pairKey]
    exact k.symm ▸ Finset.singleton_subset_iff.mpr includesH
  · have k : charge (branch true) = {Sum.inl fifthKey} := by
      simp [branch,fifthWay,firstFive,short,Coupling.three,Word.single,Word.append,charge,
        keptByFragments,keptFrag,TiedGrid.kf,inlE,fifthKey]
    rw [k]
    simp [otherKeys]

theorem preCost (b : Bool) : charge (pre b) = otherKeys := by
  have u := otherPrice.1
  rw [extraPath,charge_append] at u
  have sub : charge pairReads ⊆ otherKeys := u ▸ Finset.subset_union_right
  rw [pre,charge_append,charge_append,loadCost,Finset.union_eq_left.mpr (branchCost b),
    Finset.union_eq_left.mpr sub]

theorem lapCost :
    charge makeLap = {Sum.inl fifthKey} ∧ charge verifyFifth = {Sum.inl fifthKey} := by
  simp [verifyFifth,makeLap,short,Word.single,Word.append,charge,keptByFragments,
    keptFrag,TiedGrid.kf,inlE,fifthKey]

theorem bothCosts (b : Bool) :
    charge (together b) = otherKeys ∧ charge (apart b) = otherKeys := by
  rw [together,apart,charge_append,charge_append,preCost,lapCost.1,lapCost.2,
    Finset.union_singleton,Finset.insert_eq_of_mem (show Sum.inl fifthKey ∈ otherKeys by simp [otherKeys])]
  exact ⟨rfl,rfl⟩

end Seeker.Shared202
