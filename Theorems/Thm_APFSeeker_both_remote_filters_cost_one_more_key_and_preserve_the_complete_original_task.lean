/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_both_remote_filters_cost_one_more_key_and_preserve_the_complete_original_task
title: A remote side and its own reread consume one additional key through the original home remake
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: A remote side and its own reread consume one additional key through the original home remake. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_native_remote_make_and_reread_returns_exactly_the_selected_component
import Definitions.Def_APFSeeker_TheNativeFourthTickCutAndTheTwoPaidHomeTests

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

theorem sideKeys (s : Bool) :
    charge (keepSide s) = {stopKey s} ∧ stopKey s ∉ keys ∧
    homeKey ∉ insert (stopKey s) keys ∧ charge checkSide = {homeKey} := by
  have e : keys = resource gTwo (pKeepTwo site).val := rfl
  rw [e,ServingMotion.original_records]
  simp only [keepSide,checkSide,charge_append]
  simp [stopSide,stopKey,inspectSide,homeKey,homeSide,charge,Word.single,
    keptByFragments,keptFrag,TiedGrid.kf,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,
    TwoWaysGrid.recAt,site,far,V3.ext_iff]

theorem three : keys.card = 3 := by
  have t := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at t
  exact_mod_cast t

theorem service (C : NNReal) (hr : Respects C) {x : Room}
    (m : served.2 = x.2) (h : x.1.1 (pairKey site) = true)
    (a : satisfies C hr served) : satisfies C hr x := by
  intro t ht
  have ok := a t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val served = true at ok
  change d.val x = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    obtain ⟨⟨_,_⟩,z⟩ := x
    change served.2 = z at m
    subst z
    change Fin 2 at i
    fin_cases i <;> exact ok

theorem price {C : NNReal} {hr : Respects C} {b : Bool} {w : Word Fr gTwo gTwo}
    {z : Room} {ks : Finset (Rec gTwo)} {k : ℕ}
    (e : Executes step w (launch b) z) (h : satisfies C hr z)
    (r : charge w = ks) (n : ks.card = k) : priced C hr b w z ks k := by
  have t : calibration gTwo (charge w) = k := by
    change ((charge w).card : NNReal) = k
    rw [r,n]
  refine ⟨e,h,r,fun ε => by unfold Price086.bill86; rw [t,mul_comm],?_,?_⟩
  · exact ⟨fun a => t ▸ a.2, fun a => ⟨⟨_,e⟩,t.symm ▸ a⟩⟩
  · intro g u
    rw [← r]
    exact Close124.fitsAfter C _ e _

theorem controls (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b s : Bool) :
    priced C hr b (withSide s) (remade s) (insert (stopKey s) keys) 4 := by
  have a := (Mirror209.named C hc hr b).2.1
  refine price ?_ (service C hr rfl ?_ a.2.2.1) ?_ ?_
  · refine (executes_append step _ _ _ _).mpr ⟨picked s,?_,?_⟩
    · refine (executes_append step _ _ _ _).mpr ⟨_,?_,successful s⟩
      exact (executes_append step _ _ _ _).mpr ⟨_,a.1,lapRun101 2 _⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,lapRun101 2 _,remakeSide s⟩
  · change Function.update (picked s).1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self _ _ _
  · simp only [withSide,charge_append,outbound,lapCharge101,a.2.2.2.1,
      (sideKeys s).1,Finset.union_empty,Finset.empty_union,Finset.union_singleton]
    exact Finset.union_eq_left.mpr (Finset.Subset.trans Profile210.oldPrice
      (Finset.subset_insert _ _))
  rw [Finset.card_insert_of_notMem (sideKeys s).2.1,three]
end

end Seeker.Relay211
