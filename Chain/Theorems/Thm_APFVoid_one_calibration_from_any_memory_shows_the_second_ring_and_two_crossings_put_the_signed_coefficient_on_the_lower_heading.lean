/-
name: APFVoid_one_calibration_from_any_memory_shows_the_second_ring_and_two_crossings_put_the_signed_coefficient_on_the_lower_heading
title: One calibration from any memory shows the second ring, and two crossings put the signed coefficient on the lower heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. From any memory one calibration serves all four dial places, and leaves the grid as it was, on the three service keys.
 2. The four back signs give the real coefficient 4, 0, -4, 0, in the 093 orientation.
 3. Two crossings of the world of marks put -4, -4i, 4, 4i on the lower heading, and keep no address.
note: A mark display joined to a spatial field is a separate physical act, and is not supplied. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt
import Theorems.Thm_APFVoid_with_the_mounted_inlet_the_native_record_of_the_sign_costs_five_six_or_seven_addresses_by_how_many_lane_records_are_kept
import Definitions.Def_APFVoid_TheInletsLaneRecordsNoneOneOrTwoWithTheNativeOffersKeptSet

set_option autoImplicit false

namespace Astra.SecondDisplay093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Relay196 (present bank backSigns)

open Seeker.Frame194 (vector paired)

open Seeker.Return (settled order)

open PortDelivery093 (start)

open PortSettings093 (tune tuned)

open PortGate093 (prepare ready preparedAt displayed)

open InletControl093 (stage panel command setting)

open KeptSign093 (controlRoom settingWord)

open InletRelay093 (amplitude)

private theorem settle {s : Room} {p : Fin 4} (h : Seeker.Prepare150.atPhase 0 s p) :
    Seeker.Prepare150.atPhase 0 (settled s) p := by
  have t := (Seeker.Return.pairRun order s).2.2.2.1
  change Seeker.Return.L (settled s) = GateOrder.run order (Seeker.Return.L s) at t
  change Seeker.Return.L s = _ at h
  change Seeker.Return.L (settled s) = _
  rw [t,h]; fin_cases p <;> decide +kernel

/-- A single calibration from arbitrary memory. Expose the actual back contacts on every run. -/
theorem calibration (m : Memory) :
    ∃ n : Fin 4, ∀ k : Fin 4, let x := controlRoom m n k
      Executes step (settingWord n k) (start m) x ∧ charge (settingWord n k) ⊆ keys ∧
      x.1 = (start m).1 ∧ backSigns x = display k := by
  obtain ⟨n,go,fee,grid,phase⟩ := PortSettings093.choose (start m) 0
  let t := tuned n (start m)
  refine ⟨n,?_⟩
  intro k x
  have hk := Seeker.Prepare150.go 0 (settled t) 0 phase k.val
  rw [show Seeker.Prepare150.nextPhase 0 k.val = k by fin_cases k <;> decide +kernel] at hk
  have pre := preparedAt (tuned k t) k (settle hk) 0
  have pass := Seeker.Return.pairRun order t
  have td : Executes step (tune k) t (tuned k t) :=
    (executes_append step _ _ _ _).2 ⟨_,pass.1,Seeker.Prepare150.runs ..⟩
  have stepGrid (j : ℕ) (s : Room) : (Seeker.Prepare150.reached 0 j s).1 = s.1 := by
    induction j with
    | zero => rfl
    | succ _ ih => exact ih
  have bankCost : charge present ⊆ keys := by
    rw [Seeker.Relay196.present,Seeker.Relay196.storeWord,charge_append,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Seeker.Knock132.nativeCost 1)
      (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)
  refine ⟨?_,?_,(Seeker.Drive197.bankGrid _).trans (pre.2.2.1.trans
    ((stepGrid k.val _).trans (pass.2.2.1.trans grid))), (displayed pre.2.2.2).2⟩
  · exact (executes_append step _ _ _ _).2 ⟨_,go,(executes_append step _ _ _ _).2
      ⟨_,(executes_append step _ _ _ _).2 ⟨_,td,pre.1⟩,Seeker.Relay196.presentRuns _⟩⟩
  · change charge ((tune n).append (((tune k).append (prepare 0)).append present)) ⊆ keys
    rw [charge_append,charge_append,charge_append]
    apply Finset.union_subset fee
    apply Finset.union_subset _ bankCost
    apply Finset.union_subset _ pre.2.1
    rw [tune,charge_append,pass.2.1,Finset.empty_union]
    exact Seeker.Prepare150.cost _ _

theorem crossing (b : MarkWorld.Rc → Bool) (v : Num4) :
    Executes MarkWorld.step twoCross (b,v) (b,crossed v) ∧
    MarkWorld.resource 0 ⟨2,twoCross⟩ = ∅ := ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

/-- Read the negative lower real entry in the original singlet orientation. -/
theorem fourContacts (v : Num4) : signed v = -v.r-v.x+v.y+v.z := by
  simp [signed,crossed,MarkWorld.relay]; ring

theorem fourPhases (k : Fin 4) :
    crossed (display k) = ⟨0,0,-amplitude (setting k),quadrature k⟩ := by
  fin_cases k <;> decide +kernel

theorem source (m : Memory) : ∃ n : Fin 4, ∀ k : Fin 4, let x := controlRoom m n k
    Executes step (settingWord n k) (start m) x ∧ charge (settingWord n k) ⊆ keys ∧
    x.1 = (start m).1 ∧
    crossed (backSigns x) = ⟨0,0,-amplitude (setting k),quadrature k⟩ ∧
    signed (backSigns x) = amplitude (setting k) := by
  obtain ⟨n,all⟩ := calibration m
  refine ⟨n,?_⟩; intro k x
  obtain ⟨go,fee,grid,raw⟩ := all k
  refine ⟨go,fee,grid,?_,?_⟩
  · rw [show backSigns x = display k from raw]; exact fourPhases k
  · change -(crossed (backSigns x)).y = _
    rw [show backSigns x = display k from raw,fourPhases]; simp

end Astra.SecondDisplay093
