/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_every_finite_repetition_of_the_interior_exchange_keeps_the_full_original_service_with_three_keys
title: The unchanged serving word and every finite run have the full task and whole three-address price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The unchanged serving word and every finite run have the full task and whole three-address price. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_halves_of_joint_retention_hold_through_the_nontrivial_exchange_on_current_presentations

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

theorem paidRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (r : Setting) (n : Nat) :
    paid C hr (start site b m) (history r n) (room (now n r)) := by
  induction n with
  | zero => exact (Persistence307.original C hc hr b m r.1 r.2).2.2.2.2.2.1
  | succ n ih =>
    have payment := (Persistence307.original C hc hr b m
      (now (n+1) r).1 (now (n+1) r).2).2.2.2.2.2.1
    refine Persistence307.budget hc hr ?_ payment.2.2.1 ?_
    · rw [history]
      apply (executes_append step ..).mpr
      refine ⟨_,ih.1,?_⟩
      unfold now
      rw [Function.iterate_succ_apply']
      exact reaches _
    · rw [history,charge_append,ih.2.2.2.1,free,Finset.union_empty]

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (r : Setting) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site b (packed97 r.1 r.2)) sameWord.val ∧
    HeldEnd097.sourceFamily97 (HeldEnd097.history97 b r.1 r.2) = present r ∧
    (∀ n, paid C hr (start site b m) (history r n) (room (now n r))) := by
  obtain ⟨a,g,u,f,_⟩ := Persistence307.original C hc hr b m r.1 r.2
  exact ⟨a,g,u,f,paidRun C hc hr b m r⟩

theorem residual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b d : Bool) (m o : Memory) (r t : Setting) (n : Nat) :
    future C (start site b m) (history r n) = future C (start site d o) (history t n) ↔
    reading97 (present r) = reading97 (present t) := by
  have p := paidRun C hc hr b m r n
  have q := paidRun C hc hr d o t n
  rw [← allRuns n]
  constructor
  · intro e
    have bits (j : Fin 18) :
        value ((packed97 (now n r).1 (now n r).2).2 j) =
        value ((packed97 (now n t).1 (now n t).2).2 j) := by
      apply Bool.eq_iff_iff.mpr
      rw [← (Service097.checked97 C hc hr _ _ _ j p.1 p.2.2.2.1 p.2.2.1).2.2.1,
        ← (Service097.checked97 C hc hr _ _ _ j q.1 q.2.2.2.1 q.2.2.1).2.2.1]
      exact Iff.of_eq (congrFun (congrFun e gTwo) (cellTest90 j))
    have eq := (Five097.packedBits97 (now n r).1 (now n r).2).symm.trans
      ((congrArg₂ Prod.mk (bits 4) (congrArg₂ Prod.mk (bits 13) (bits 17))).trans
        (Five097.packedBits97 (now n t).1 (now n t).2))
    exact congrArg flatFinish (congrArg raw97 eq)
  · intro e
    funext k a
    apply propext
    unfold future
    rw [p.2.2.2.2.2 a,q.2.2.2.2.2 a,e]

end Seeker.Receiver311
