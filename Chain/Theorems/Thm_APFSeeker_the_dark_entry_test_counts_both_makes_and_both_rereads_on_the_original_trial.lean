/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_the_dark_entry_test_counts_both_makes_and_both_rereads_on_the_original_trial
title: The two detector addresses, the fourth tick intervention and the original service count each key once
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: The two detector addresses, the fourth tick intervention and the original service count each key once. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFourthTickInterventionAndTheCommonRemoteDetector

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem probeCharge :
    charge probeWord = {rowKey,stopKey false} ∧ rowKey ∉ insert (stopKey false) keys := by
  rw [probeWord,charge_append,charge_append,(sideKeys false).1]
  constructor
  · have h : charge (Word.single chooseRow) = {rowKey} := by
      simp [charge,Word.single,chooseRow,rowKey,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    have k : charge (Word.single readRow) = {rowKey} := by
      simp [charge,Word.single,readRow,rowKey,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    rw [h,k,Finset.union_idempotent,Finset.union_comm,Finset.singleton_union]
  · change rowKey ∉ insert (stopKey false) (resource gTwo (pKeepTwo site).val)
    rw [ServingMotion.original_records]
    simp [stopKey,rowKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt]

theorem newPrice (s : Bool) :
    charge (changed s) = insert (eastKey s) keys ∧
    eastKey s ∉ insert rowKey (insert (stopKey false) keys) := by
  rw [changed,changeFlight,charge_append,charge_append,charge_append,
    Coupling.cost.2.1,(cut served).2.2.2.1,(cut served).2.2.2.2]
  have e : keys = resource gTwo (pKeepTwo site).val := rfl
  have h : charge (Word.single (selectEast s)) = {eastKey s} := by
    simp [charge,Word.single,selectEast,eastKey,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  constructor
  · rw [h,Finset.empty_union,Finset.union_empty,Finset.union_singleton]
  rw [e,ServingMotion.original_records]
  simp [eastKey,stopKey,rowKey,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt,
    inlE,inrE,site,east,far,V3.ext_iff]

theorem count (s : Bool) :
    charge (tested s) = insert (eastKey s) (insert rowKey (insert (stopKey false) keys)) ∧
    (insert (eastKey s) (insert rowKey (insert (stopKey false) keys))).card = 6 ∧
    (insert (eastKey s) keys).card = 4 := by
  have h := (newPrice s).2
  have k : eastKey s ∉ keys := fun t => h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem t))
  rw [tested,charge_append,(newPrice s).1,probeCharge.1,
    Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem probeCharge.2,
    Finset.card_insert_of_notMem (sideKeys false).2.1,Finset.card_insert_of_notMem k,three]
  refine ⟨?_,rfl,rfl⟩
  ext
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem basicPrice :
    charge ((Coupling.trial.append outbound).append probeWord) =
      insert rowKey (insert (stopKey false) keys) ∧
    (insert rowKey (insert (stopKey false) keys)).card = 5 := by
  rw [charge_append,charge_append,Coupling.cost.2.1,outbound,lapCharge101,Finset.union_empty,
    probeCharge.1,Finset.card_insert_of_notMem probeCharge.2,
    Finset.card_insert_of_notMem (sideKeys false).2.1,three]
  refine ⟨?_,rfl⟩
  ext
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto
end

end Seeker.Relay211
