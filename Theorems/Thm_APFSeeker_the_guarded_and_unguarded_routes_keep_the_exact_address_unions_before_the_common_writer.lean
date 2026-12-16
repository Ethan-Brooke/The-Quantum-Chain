/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_the_guarded_and_unguarded_routes_keep_the_exact_address_unions_before_the_common_writer
title: The crossed test and route matrix has the same exact price including every preexisting key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: The crossed test and route matrix has the same exact price including every preexisting key. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_final_room_is_reachable_from_either_memory_on_the_same_already_paid_keys
import Theorems.Thm_APFSeeker_the_two_positive_mark_reads_distinguish_the_settings_without_moving_the_field
import Theorems.Thm_APFSeeker_the_reread_and_both_remakes_execute_from_every_held_setting_at_the_original_source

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

theorem sevenOld : keys ⊆ sevenKeys :=
  Finset.Subset.trans (Finset.subset_insert _ _) (Finset.Subset.trans (Finset.subset_insert _ _)
    (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)))

theorem leadPrice : charge lead = sevenKeys := by
  have h : charge send = {Sum.inl startKey} := by
    simp [send,Word.single,charge,keptByFragments,keptFrag,
      APFPaper6.TiedGrid.kf,inlE,startKey]
  rw [lead,charge_append,loadCost,h,Finset.union_singleton]
  rfl

theorem loadedPrice (a : Pair) : charge (earlyLoad a) = sevenKeys := by
  rw [earlyLoad,charge_append,leadPrice]
  exact Finset.union_eq_left.mpr (Finset.Subset.trans (wireBound _) sevenOld)

theorem viaPrice (b : Option Bool) : sevenKeys ∪ charge (pass b) = sevenKeys := by
  have h := allCost b
  change charge ((lead.append (between b)).append pairReads) = _ at h
  rw [charge_append,charge_append,leadPrice,Finset.union_assoc] at h
  rw [pass,charge_append]
  exact h

theorem basicPrices (a : Pair) (g : Bool) (b : Option Bool) :
    charge (unguarded a b) = sevenKeys ∧ charge (checked a g b) = sevenKeys ∧
    charge (returning a b) = throughKeys ∧ charge (recording a b) = detectedKeys ∧
    charge (withKnocks a b) = throughKeys := by
  have u : charge (unguarded a b) = sevenKeys := by
    rw [unguarded,charge_append,loadedPrice,viaPrice]
  have j : charge (checked a g b) = sevenKeys := by
    rw [checked,charge_append,charge_append,loadedPrice,
      Finset.union_eq_left.mpr (Finset.Subset.trans (askCost _) sevenOld),viaPrice]
  have r : charge (returning a b) = throughKeys := by
    have k := (throughCost b).1
    rw [collect,charge_append,allCost] at k
    rw [returning,charge_append,u,k]
  refine ⟨u,j,r,?_,?_⟩
  · have k := (probeCost b).1
    rw [checkResult,charge_append,(throughCost b).1] at k
    rw [recording,charge_append,r,k]
  · have k := (throughCost b).1
    rw [collect,charge_append,allCost] at k
    rw [withKnocks,bothWord,charge_append,charge_append,charge_append,u,
      Finset.union_eq_left.mpr (Finset.Subset.trans (Knock132.nativeCost 0) sevenOld),
      Finset.union_eq_left.mpr (Finset.Subset.trans (Knock132.nativeCost 1) sevenOld),k]

theorem checkedRun {s : Bool} (r : Executes step Coupling.trial (launch s) s0)
    (a : Pair) (g : Bool) (b : Option Bool) (z : Room) :
    Executes step (checked a g b) (launch s) z ↔
      permitted a g = true ∧ z = prepared a (arrival b) := by
  rw [checked,executes_append]
  constructor
  · rintro ⟨x,u,v⟩
    obtain ⟨y,l,h⟩ := (executes_append step (earlyLoad a) (ask g) _ _).mp u
    have eq := (Pair083.reached83 _ l).symm.trans (Pair083.reached83 _ (earlyRun r a))
    subst y
    obtain ⟨e,t⟩ := (offered a source g x).mp h
    subst x
    exact ⟨e,(Pair083.reached83 _ v).symm.trans (Pair083.reached83 _ (allRoutes a b))⟩
  · rintro ⟨e,rfl⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,earlyRun r a,(offered a source g _).mpr ⟨e,rfl⟩⟩,allRoutes a b⟩

theorem checkedPaid (C : NNReal) {s : Bool} (r : Executes step Coupling.trial (launch s) s0)
    (a : Pair) (g : Bool) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,checked a g b⟩ ↔
      permitted a g = true ∧ 7 ≤ cap C gTwo := by
  change ((∃ z, Executes step (checked a g b) (launch s) z) ∧
    calibration gTwo (charge (checked a g b)) ≤ _) ↔ _
  rw [(basicPrices a g b).2.1,counts.1]
  exact and_congr ⟨fun ⟨z,k⟩ => ((checkedRun r a g b z).mp k).1,
    fun e => ⟨_,(checkedRun r a g b _).mpr ⟨e,rfl⟩⟩⟩ Iff.rfl

end Seeker.Route208
