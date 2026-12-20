/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_contact_preserves_and_reflects_every_joint_class_at_the_paid_boundary
title: All joint distinctions survive exactly as distinguishable whole histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: All joint distinctions survive exactly as distinguishable whole histories. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_paid_continuations_identify_precisely_the_switched_joint_reading

set_option autoImplicit false

namespace Seeker.Persistence307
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

theorem retained (x y u v : D) :
    targetJoint x y = targetJoint u v ↔ joint97 x y = joint97 u v := by
  unfold targetJoint joint97
  rw [Groups097.phaseClass97,Groups097.phaseClass97]
  exact (by decide +kernel : ∀ i j k l : D,
    (group97 (target i j).1 = group97 (target k l).1 ∧
      (group97 (target i j).1 = false ∨ (target i j).2 = (target k l).2)) ↔
    (group97 i = group97 k ∧ (group97 i = false ∨ j = l))) x y u v

theorem survives (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool)
    (m : Memory) (x y u v : D) :
    let s := start site e m
    (∀ (k : Ctx) (q : Word Fr gTwo k),
      InClass C gTwo s ⟨k,(path x y).append q⟩ ↔
      InClass C gTwo s ⟨k,(path u v).append q⟩) ↔
      joint97 x y = joint97 u v := by
  intro s
  let i := (target u v).1
  let j := (target u v).2
  have left := exactFuture C hc hr e m x y i j
  have right := (exactFuture C hc hr e m u v i j).mpr rfl
  rw [← retained]
  exact ⟨fun same => left.mp (fun k q => (same k q).trans (right k q)),
    fun eq k q => (left.mpr eq k q).trans (right k q).symm⟩

theorem forwardPositive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    let read := Seeker.Families090.cellTest90 4
    (∃ r, paid C hr s ((path b a).append read) r) ∧
    ¬ InClass C gTwo s ⟨gTwo,(path a a).append read⟩ := by
  have yes := (original C hc hr e m b a).2.2.2.2.2.2.2.2 4
  have no := (original C hc hr e m a a).2.2.2.2.2.2.2.2 4
  exact ⟨yes.2.2.2 rfl,fun h => Bool.false_ne_true (no.2.2.1.mp h)⟩

end Seeker.Persistence307
