/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_filtered_routes_preserve_the_complete_held_tasks_at_all_three_homes
title: The new filter runs from the original third stop and both served books are reread before the common tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: The new filter runs from the original third stop and both served books are reread before the common tick. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_single_way_makings_run_on_the_two_selected_clock_cuts
import Theorems.Thm_APFSeeker_the_four_admitted_filter_settings_give_both_choices_of_each_incoming_row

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

theorem pathRuns {b : Bool} (e : Executes step Coupling.trial (launch b) s0) :
    Executes step path (launch b) s3 := by
  obtain ⟨a,u,v⟩ := threeStops
  have b0 := (executes_append step _ _ _ _).mpr ⟨s0,e,a⟩
  have b1 := (executes_append step _ _ _ _).mpr ⟨s1,b0,u⟩
  exact (executes_append step _ _ _ _).mpr ⟨s2,b1,v⟩

theorem actual (a b : Bool) : Executes step (route a b) s3 (waiting a b) :=
  runRoute a b s3 field3

theorem different (a b : Bool) (p : V3) : pairKey p ≠ addr a b := by
  unfold addr
  split <;> intro h <;> nomatch h

theorem pairOn (a b : Bool) (p : V3) (h : src p) :
    (waiting a b).1.1 (pairKey p) = true := by
  change Function.update s3.1.1 (addr a b) true (pairKey p) = true
  rw [Function.update_of_ne (different a b p)]
  exact entries p h

theorem repeatReads (a b : Bool) : Executes step pairReads (waiting a b) (waiting a b) := by
  have one (p : V3) (h : src p) : Executes step (checkAt p) (waiting a b) (waiting a b) :=
    ⟨waiting a b,⟨pairOn a b p h,rfl⟩,rfl⟩
  exact (executes_append step _ _ _ _).mpr
    ⟨waiting a b,one site (Or.inl rfl),one north (Or.inr (Or.inl rfl))⟩

theorem afterMake (C : NNReal) (hr : Respects C) (p : V3) (h : src p)
    (z : Room) (k : TiedGrid.Rc) (F : JField)
    (e : ∀ v, src v → (updated (ServingMotion.finish z) k F).1.1 (pairKey v) = true) :
    let u := updated (ServingMotion.finish z) k F
    let v := carry u (right F)
    servedAt C hr p u ∧ servedAt C hr p v ∧
    Seeker.Return.cls C u ≠ (alignTwo C hr p).carrier ∧
    Seeker.Return.cls C v ≠ (alignTwo C hr p).carrier := by
  have a := taskAndClass C hr (updated z k F) e F p h
  have b := taskAndClass C hr (updated z k F) e (right F) p h
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem stillHeld (C : NNReal) (hr : Respects C) (p : V3) (h : src p) (a b : Bool) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p (waiting a b) ∧ servedAt C hr p (finished a b) ∧
    Seeker.Return.cls C (waiting a b) ≠ (alignTwo C hr p).carrier ∧
    Seeker.Return.cls C (finished a b) ≠ (alignTwo C hr p).carrier := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  exact ⟨Set.mem_singleton _,afterMake C hr p h z (addr a b) (offered a b) (pairOn a b)⟩

theorem runBoth {b : Bool} (e : Executes step Coupling.trial (launch b) s0) (u v : Bool) :
    Executes step (prefixWord u v) (launch b) (waiting u v) ∧
    step gTwo afterOne (.grid _ (.tick2 (0,0))) (waiting u v) (joined u v) ∧
    Executes step (totalWord u v) (launch b) (finished u v) := by
  have a := (executes_append step _ _ _ _).mpr ⟨s3,pathRuns e,actual u v⟩
  have c := (executes_append step _ _ _ _).mpr ⟨waiting u v,a,repeatReads u v⟩
  exact ⟨c,⟨trivial,rfl⟩,(executes_append step _ _ _ _).mpr ⟨waiting u v,c,lastLap (waiting u v)⟩⟩

end Seeker.Flanks201
