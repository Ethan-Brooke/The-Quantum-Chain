/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_separated_entry_is_readable_after_the_original_write_and_distinguishes_its_carrier
title: Reading the positive preparation at its own clock distinguishes the new writer cut from the designated carrier
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original native second-way book read, the actual served pair write, and Paper 1 Supplement v9.28 on continuation profiles.
status: The priced positive preparation and either named launch.
statement: The separated positive bit is present after the pair write and service, absent from the original occupant's book, and distinguishable by one native reread at its proper clock. The complete served history with this test reuses the fourth key.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheClockedRereadOfTheSeparatedPreparation
import Theorems.Thm_APFSeeker_the_prewrite_flight_and_original_service_execute_with_their_full_address_union

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Match128
open Seeker.Contact (Memory)
open Seeker.Dispatch (keys Room)
open Seeker.Return (cls)

namespace Seeker.Probe128

theorem book (b : Bool) (m : Memory) :
    (atPair b m).1.1 (pairKey site) = false ∧
    (written b m).1.1 (pairKey site) = true ∧
    (written b m).1.1 entry = true ∧ (finished b m).1.1 entry = true := by
  have diff : entry ≠ pairKey site := by intro eq; cases eq
  change Function.update (fun _ => false) entry true (pairKey site) = false ∧
    (Function.update (Function.update (fun _ => false) entry true) (pairKey site) true) (pairKey site) = true ∧
    (Function.update (Function.update (fun _ => false) entry true) (pairKey site) true) entry = true ∧
    (Function.update (Function.update (fun _ => false) entry true) (pairKey site) true) entry = true
  simp [Function.update_of_ne,diff,Ne.symm diff]

theorem runIff (x : Room) : (∃ y, Executes step probe x y) ↔ x.1.1 entry = true := by
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,_,⟨on,_⟩,_⟩
    exact on
  · intro on
    exact ⟨_,_,⟨trivial,rfl⟩,_,⟨on,rfl⟩,rfl⟩

theorem rereadPrice : charge probe = {key} := by
  simp [probe,t0,TickOrbit101.tick,TickOrbit101.phase,TickOrbit101.next,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,key,inlE]

theorem classDifferent (C : NNReal) (hr : Respects C) (b : Bool) (m : Memory)
    (one : 1 ≤ cap C gTwo) :
    cls C (written b m) ≠ (alignTwo C hr site).carrier := by
  let q : WordFrom Fr gTwo := ⟨_,probe⟩
  let ask : APFB01.PhysicalState (InClass C gTwo) → Prop :=
    Quot.lift (fun x : Room => InClass C gTwo x q) (by intro x y e; exact congrFun e q)
  intro eq
  have yes : InClass C gTwo (written b m) q := by
    refine ⟨(runIff _).2 (book b m).2.2.1,?_⟩
    change calibration gTwo (charge probe) ≤ _
    simpa [rereadPrice,calibration] using one
  have transfer := congrArg ask eq
  change InClass C gTwo (written b m) q = InClass C gTwo (occTwo site) q at transfer
  have positive := (runIff _).1 (transfer.mp yes).1
  change decide (entry = pairKey site) = true at positive
  exact (by decide : decide (entry = pairKey site) ≠ true) positive

theorem afterPrice : charge (word.append probe) = insert key keys := by
  rw [charge_append,Run128.chargeAll,rereadPrice]
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))

end Seeker.Probe128
