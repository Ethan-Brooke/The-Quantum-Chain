/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_the_same_positive_probe_opens_after_either_intervention_and_fails_on_the_uninterrupted_trial
title: The original served trial, the two actual interventions, a single positive detector, full task and whole prefix union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: The original served trial, the two actual interventions, a single positive detector, full task and whole prefix union. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_fourth_tick_side_opens_the_same_dark_entry_with_opposite_signs
import Theorems.Thm_APFSeeker_the_dark_entry_test_counts_both_makes_and_both_rereads_on_the_original_trial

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

open APFPaper6.TwoWays (gainSecond)

theorem noResponse :
    ¬ ∃ z, Executes step probeWord (room101 2 served) z := by
  intro t
  have h := necessary _ t
  rw [dark] at h
  simp [TwoWays.firstOpen,gainSecond,MarkWorld.partOn] at h

theorem response (s : Bool) : Executes step probeWord (afterEast s) (found (afterEast s)) := by
  apply sufficient
  rw [oneOpen]
  cases s <;> simp [TwoWays.firstOpen,gainSecond,MarkWorld.partOn]

theorem accepted (s : Bool) :
    (found (afterEast s)).1.1 (TiedGrid.wayRec true (0,0) site true) = true ∧
    (found (afterEast s)).1.1 (TiedGrid.wayRec false (0,0) far false) = true ∧
    (found (afterEast s)).1.1 (TiedGrid.wayRec false (0,1) east s) = true ∧
    (found (afterEast s)).1.1 (pairKey site) = true := by
  let k := TiedGrid.wayRec true (0,0) site true
  let l := TiedGrid.wayRec false (0,0) far false
  let m := TiedGrid.wayRec false (0,1) east s
  let f := Function.update (Function.update (Function.update served.1.1 m true) l true) k true
  change f k = true ∧ f l = true ∧ f m = true ∧ f (pairKey site) = true
  have paid : served.1.1 (pairKey site) = true := by
    change decide (pairKey site = pairKey site) = true
    simp
  have km : m ≠ k := by simp [m,k,TiedGrid.wayRec,TwoWaysGrid.recAt]
  have lm : m ≠ l := by simp [m,l,TiedGrid.wayRec,TwoWaysGrid.recAt,east,far,V3.ext_iff]
  have kl : l ≠ k := by simp [l,k,TiedGrid.wayRec,TwoWaysGrid.recAt]
  have kp : pairKey site ≠ k := by unfold k; intro e; cases e
  have lp : pairKey site ≠ l := by unfold l; intro e; cases e
  have mp : pairKey site ≠ m := by unfold m; intro e; cases e
  simp [f,km,lm,kl,kp,lp,mp,paid]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (Coupling.trial.append outbound) (room101 2 served) ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,(Coupling.trial.append outbound).append probeWord⟩ ∧
    ∀ s, priced C hr b (changed s) (afterEast s) (insert (eastKey s) keys) 4 ∧
      priced C hr b (tested s) (found (afterEast s))
        (insert (eastKey s) (insert rowKey (insert (stopKey false) keys))) 6 := by
  obtain ⟨a,h,_⟩ := Mirror209.named C hc hr b
  have t := extend C hr b _ _ _ _ h (lapRun101 2 served)
    (by rw [lapCharge101]; exact Finset.empty_subset _)
    (Profile210.preservesTask C hr (x:=served) rfl rfl h.2.2.1)
  refine ⟨a,h,t,fun e => noResponse ((t.2.2.2.2.2 probeWord).mp e).1,?_⟩
  intro s
  have ex := (executes_append step _ _ _ _).mpr ⟨_,h.1,intervention s⟩
  have keep : (afterEast s).1.1 (pairKey site) = true := by
    change Function.update served.1.1 (TiedGrid.wayRec false (0,1) east s) true
      (pairKey site) = true
    rw [Function.update_of_ne (by intro e; cases e)]
    change decide (pairKey site = pairKey site) = true
    simp
  exact ⟨price ex (service C hr rfl keep h.2.2.1) (newPrice s).1 (count s).2.2,
    price ((executes_append step _ _ _ _).mpr ⟨_,ex,response s⟩)
      (service C hr rfl (accepted s).2.2.2 h.2.2.1) (count s).1 (count s).2.1⟩
end

end Seeker.Relay211
