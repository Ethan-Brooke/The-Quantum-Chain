/-
APF Foundation Ledger — private research, Seeker 257
name: APFSeeker_the_two_admitted_arrivals_keep_opposite_signs_in_every_local_quarter_turn_frame
title: Two times reached after one positive read retain opposite signs in all local quarter-turn frames
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 2 Foundational Gauge Program Supplement v2.14 on orbit and fiber, APFSib.Links, Origin248, Arrival255, Start256.
statement: Independent local turns preserve the incoming sign on every field. For the two original admitted services after capture the signs differ even in separately chosen frames.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_timings_execute_after_the_unique_positive_read_and_only_one_matches_both_rows

set_option autoImplicit false

namespace Seeker.Frame257

open APFOne APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Links
open Seeker.Contact (Memory)
open Seeker.Origin248 (earlierSign bottom)
open APFOne.TicksBeforePair (site)
open Seeker.Arrival255 (src later twoSigns)
open Seeker.Start256 (receipt trial savedBit atTime named256)

theorem together (a b : Num4) (n : ℕ) :
    (((iTurn^[n]) a).r = ((iTurn^[n]) b).r ∧ ((iTurn^[n]) a).x = ((iTurn^[n]) b).x) ↔
    a.r = b.r ∧ a.x = b.x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',iTurn_apply,iTurn_apply]
    simp only [neg_inj]
    exact and_comm.trans ih

theorem columnEquality (a : Num4) (n : ℕ) :
    (((iTurn^[n]) a).r = ((iTurn^[n]) a).y ∧ ((iTurn^[n]) a).x = ((iTurn^[n]) a).z) ↔
    a.r = a.y ∧ a.x = a.z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',iTurn_apply]
    simp only [neg_inj]
    exact and_comm.trans ih

theorem firstFrame (g : V3 → ZMod 4) (F : JField) :
    earlierSign (turnFirstAtEach g F) = earlierSign F := by
  apply Bool.eq_iff_iff.mpr
  simp only [earlierSign,Bool.and_eq_true,beq_iff_eq]
  exact columnEquality (swapJ (F site bottom)).1 (g site).val

theorem secondFrame (g : V3 → ZMod 4) (F : JField) :
    earlierSign (turnSecondAtEach g F) = earlierSign F := by
  apply Bool.eq_iff_iff.mpr
  simp only [earlierSign,Bool.and_eq_true,beq_iff_eq]
  exact together (F site bottom).1 (F site bottom).2 (g bottom).val

theorem frame (g h : V3 → ZMod 4) (F : JField) :
    earlierSign (turnFirstAtEach g (turnSecondAtEach h F)) = earlierSign F := by
  rw [firstFrame,secondFrame]

theorem separated (m : Memory) (g h u v : V3 → ZMod 4) :
    turnFirstAtEach g (turnSecondAtEach h (src m).1.2) ≠
      turnFirstAtEach u (turnSecondAtEach v (later (src m)).1.2) := by
  intro eq
  have t := congrArg earlierSign eq
  obtain ⟨_,_,p,q,_⟩ := twoSigns m
  rw [frame,frame,p,q] at t
  contradiction

theorem named257 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := src m
    let b := savedBit m
    let y := Timing247.captured x
    APFPaper1.Continuation.Executes APFOne.step Timing247.onset x y ∧
    APFPaper1.Continuation.Executes APFOne.step (Start256.watch b) y y ∧
    receipt C hr m true (trial b true) ∧ receipt C hr m false (trial b false) ∧
    ∀ g h u v : V3 → ZMod 4,
      turnFirstAtEach g (turnSecondAtEach h y.1.2) ≠
      turnFirstAtEach u (turnSecondAtEach v (later y).1.2) := by
  intro x b y
  obtain ⟨a,r,_,_,_,_,_,_,_⟩ := named256 C hc hr m
  refine ⟨a,r,(Start256.runIf C hc hr m b true).mpr rfl,
    (Start256.runIf C hc hr m b false).mpr rfl,?_⟩
  intro g h u v
  have eq : y.1 = x.1 := (Timing247.enter x).2.2.1
  have z := Start256.gridOnly eq
  rw [z,eq]
  exact separated m g h u v

end Seeker.Frame257
