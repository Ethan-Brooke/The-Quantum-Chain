/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_the_original_trial_preserves_all_tasks_and_priced_futures_under_both_early_choices
title: All three full task families at the early setting and through each entire original history with both future guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: All three full task families at the early setting and through each entire original history with both future guards. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_guarded_and_unguarded_routes_keep_the_exact_address_unions_before_the_common_writer

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem keepAll (C : NNReal) (hr : Respects C) (a : Pair) (x : Room)
    (h : ∀ p, src p → servedAt C hr p x) : paidTask C hr (prepared a x) :=
  fun p m => ⟨Set.mem_singleton _,carryTask C hr p x _ rfl (setPair a x).2 (h p m)⟩

theorem readyTask (C : NNReal) (hr : Respects C) (a : Pair) :
    paidTask C hr (prepared a source) := by
  apply keepAll
  intro p m
  exact onSource C hr p m source.1.2

theorem throughEnd (C : NNReal) (hr : Respects C) {s : Bool}
    (r : Executes step Coupling.trial (launch s) s0) (a : Pair) (b : Option Bool) :
    returnedRun C hr s a b := by
  obtain ⟨u,_,v,t,_⟩ := basicPrices a false b
  have k := returnEnd r a b
  have on (h : b = none) :
      charged C s (recording a b) (prepared a registered) detectedKeys 9 := by
    subst b
    exact account C s _ _ _ _ ((executes_append step _ _ _ _).mpr ⟨_,k,litHub a⟩)
      t (by simpa using (probeCost none).2)
  refine ⟨allRoutes a b,account C s _ _ _ _ (routeEnd r a b) u (by simpa using counts.1),
    holdReturn a b,account C s _ _ _ _ k v (by simpa using (throughCost b).2),
    rfl,rfl,(setPair a _).1,keepAll C hr a (arrival b) (fun p m => onSource C hr p m _),
    keepAll C hr a _ (allTasks C hr _),stillOpen a b,?_,?_⟩
  · constructor
    · rintro ⟨z,e⟩
      obtain ⟨x,f,y⟩ := (executes_append step (returning a b) detect _ _).mp e
      have eq := (Pair083.reached83 _ f).symm.trans (Pair083.reached83 _ k)
      subst x
      exact (stillOpen a b).mp ⟨z,y⟩
    · exact fun e => ⟨_,(on e).1⟩
  · rintro e
    subst b
    exact ⟨outBefore _,outAfter,litHub a,on rfl,keepAll C hr a _ (completeTasks C hr)⟩

theorem guardedReturn (C : NNReal) {s : Bool} (r : Executes step Coupling.trial (launch s) s0)
    (a : Pair) (g : Bool) (b : Option Bool) :
    let w := (checked a g b).append combine
    (InClass C gTwo (launch s) ⟨gTwo,w⟩ ↔ permitted a g = true ∧ 8 ≤ cap C gTwo) ∧
    (permitted a g = true → charged C s w (prepared a (finishAt (near b))) throughKeys 8) := by
  have e : charge ((checked a g b).append combine) = throughKeys := by
    have h := (throughCost b).1
    rw [collect,charge_append,allCost] at h
    rw [charge_append,(basicPrices a g b).2.1,h]
  have k (p : permitted a g = true) :
      charged C s ((checked a g b).append combine)
        (prepared a (finishAt (near b))) throughKeys 8 :=
    account C s _ _ _ _ ((executes_append step _ _ _ _).mpr
      ⟨_,(checkedRun r a g b _).mpr ⟨p,rfl⟩,holdReturn a b⟩) e (by simpa using (throughCost b).2)
  refine ⟨⟨?_,?_⟩,k⟩
  · intro h
    obtain ⟨z,u⟩ := h.1
    obtain ⟨y,v,_⟩ := (executes_append step (checked a g b) combine _ _).mp u
    have p := ((checkedRun r a g b y).mp v).1
    exact ⟨p,by simpa using ((k p).2.2.2.1.mp h)⟩
  · rintro ⟨p,h⟩
    exact (k p).2.2.2.1.mpr (by simpa using h)

end Seeker.Route208
