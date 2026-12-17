/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_one_fixed_home_side_test_distinguishes_the_actual_returns_on_the_whole_bill
title: One common fresh positive home test separates the two remade fields without consulting the remote book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: One common fresh positive home test separates the two remade fields without consulting the remote book. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_repetition_reaches_the_two_mixtures_in_the_original_three_key_service
import Theorems.Thm_APFSeeker_both_remote_filters_cost_one_more_key_and_preserve_the_complete_original_task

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

theorem checkTrue : Executes step checkSide (remade true) (act homeSide (remade true)) := by
  refine (executes_append step _ _ _ _).mpr ⟨act homeSide (remade true),
    ⟨_,⟨?_,rfl⟩,rfl⟩,⟨_,⟨?_,rfl⟩,rfl⟩⟩
  · change ∃ p, TwoWays.secondOpen false ((remade true).1.2 p site)
    refine ⟨site,?_⟩
    rw [afterWrite,arrive]
    simp [TwoWays.secondOpen,MarkWorld.SideOpen]
  · change Function.update (remade true).1.1 (TiedGrid.wayRec false (0,0) site false) true
      (TiedGrid.wayRec false (0,0) site false) = true
    exact Function.update_self _ _ _

theorem checkFalse : ¬ ∃ z, Executes step checkSide (remade false) z := by
  rintro ⟨z,e⟩
  obtain ⟨_,h,_⟩ := (executes_append step _ _ _ _).mp e
  obtain ⟨p,a⟩ := (Profile210.runOne homeSide (remade false)).mp ⟨_,h⟩
  change TwoWays.secondOpen false (onlyAtJ site site
    (gainPair false ((room101 2 (picked false)).1.2 site site)) p site) at a
  rw [arrive] at a
  by_cases b : p = site <;>
    simp [onlyAtJ,b,gainPair,zeroJ,TwoWays.secondOpen,MarkWorld.SideOpen] at a

theorem checkCost (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b s : Bool) :
    charge (checkedWord s) = insert homeKey (insert (stopKey s) keys) ∧
    (insert homeKey (insert (stopKey s) keys)).card = 5 := by
  obtain ⟨_,a,t,q⟩ := sideKeys s
  rw [checkedWord,charge_append,(controls C hc hr b s).2.2.1,q,Finset.union_singleton,
    Finset.card_insert_of_notMem t,Finset.card_insert_of_notMem a,three]
  exact ⟨rfl,rfl⟩

theorem detector (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    priced C hr b (checkedWord true) (act homeSide (remade true))
      (insert homeKey (insert (stopKey true) keys)) 5 ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,checkedWord false⟩ := by
  have a := controls C hc hr b true
  have f := controls C hc hr b false
  obtain ⟨v,k⟩ := checkCost C hc hr b true
  refine ⟨price ((executes_append step _ _ _ _).mpr ⟨_,a.1,checkTrue⟩)
    (service C hr rfl ?_ (Mirror209.named C hc hr b).2.1.2.2.1) v k,
    fun h => checkFalse ((f.2.2.2.2.2 checkSide).mp h).1⟩
  change Function.update (remade true).1.1 (TiedGrid.wayRec false (0,0) site false) true
    (pairKey site) = true
  rw [Function.update_of_ne (by intro e; cases e)]
  change Function.update (picked true).1.1 (pairKey site) true (pairKey site) = true
  exact Function.update_self _ _ _
end

end Seeker.Relay211
