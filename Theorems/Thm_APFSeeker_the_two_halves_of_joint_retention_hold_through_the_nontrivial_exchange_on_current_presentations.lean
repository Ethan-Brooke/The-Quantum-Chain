/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_two_halves_of_joint_retention_hold_through_the_nontrivial_exchange_on_current_presentations
title: The canonical room and joint class determine one another through every exchange
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The canonical room and joint class determine one another through every exchange. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_interior_exchange_is_a_free_involution_on_raw_rooms_and_changes_two_of_the_five_finishes

set_option autoImplicit false

namespace Seeker.Receiver311
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Persistence307 (paid finish)
open APFOccupant.Retains507 APFSib.ScopeSteps
open Seeker.HeldEnd097 (reading97)
open Seeker.Families090 (cellTest90)

theorem both (r t : Setting) : room r = room t ↔ reading97 (present r) = reading97 (present t) := by
  rw [present,present,Ground098.sourceValue98,Ground098.sourceValue98]
  exact (Original097.boundary97 ..).2

theorem retained : RetainsOnlyJoint Set.univ present reading97 room ∧
    RetainsTheJoint Set.univ present reading97 room :=
  ⟨fun r _ t _ => (both r t).mpr,fun r _ t _ => (both r t).mp⟩

theorem current : KeepsTheDomain Set.univ swap ∧ ActsOnTheHeldPart Set.univ room swap := by
  refine ⟨fun _ _ => Set.mem_univ _,?_⟩
  intro r _ t _ h
  rw [← action,← action,h]

/-- The operation on labels is witnessed by the exact native action, including all raw forms. -/
theorem closed : ActsThrough Set.univ (fun r => reading97 (present r)) swap ∧
    (∀ r, Executes step move (room r) (room (swap r))) ∧
    (∃ r, reading97 (present r) ≠ reading97 (present (swap r))) := by
  refine ⟨inside_both_halves_an_operation_on_the_held_part_acts_through_the_joint_reading
    _ _ _ _ retained.1 retained.2 swap current.1 current.2,reaches,?_⟩
  exact ⟨((false,false),(true,false)),fun e => different ((both _ _).mpr e)⟩

theorem changeIff (r : Setting) : room r ≠ room (swap r) ↔
    group97 r.1 = true ∧ r.2.1 ≠ r.2.2 := by
  rw [Ne,both,present,present,Ground098.sourceValue98,Ground098.sourceValue98,
    joint97,joint97,Groups097.phaseClass97]
  exact (by decide +kernel : ∀ x y : D, ¬ (group97 x = group97 x ∧
    (group97 x = false ∨ y = (y.2,y.1))) ↔ group97 x = true ∧ y.1 ≠ y.2) r.1 r.2

theorem allRuns (n : Nat) (r t : Setting) :
    room (now n r) = room (now n t) ↔ reading97 (present r) = reading97 (present t) := by
  induction n with
  | zero => exact both r t
  | succ n ih =>
    have e (s : Setting) : room (now (n+1) s) = moved (room (now n s)) := by
      rw [now,Function.iterate_succ_apply',← action]
      rfl
    rw [e,e,← ih]
    exact ⟨fun h => (undo _).symm.trans ((congrArg moved h).trans (undo _)),congrArg moved⟩

end Seeker.Receiver311
