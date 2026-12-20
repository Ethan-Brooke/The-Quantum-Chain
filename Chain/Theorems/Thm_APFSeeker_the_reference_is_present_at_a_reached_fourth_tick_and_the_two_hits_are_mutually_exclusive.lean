/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_reference_is_present_at_a_reached_fourth_tick_and_the_two_hits_are_mutually_exclusive
title: The fourth tick is a reached physical cut and fixes which of the two offers can run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: The fourth tick is a reached physical cut and fixes which of the two offers can run. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_common_test_of_the_fresh_port_reads_the_relative_sign_on_the_actual_arrivals
import Theorems.Thm_APFSeeker_either_fresh_port_records_the_actual_relative_sign_with_a_whole_eight_key_bill

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem reachedFour (s : Room) (a : Bool) (h : s.1.2 = input a) :
    let u := (FieldLap130.lap true).append (Word.single Pre128.t0)
    let v := Word.cons Pre128.t1 (Word.single Pre128.t2)
    u.append v = flight ∧
    ∃ y : St Pre128.c1, Executes step u s y ∧ Executes step v y (move s) ∧
      y.1.2 = four (input a) ∧ y.1.2 east remote = j 0 (-32) (if a then -32 else 32) 0 ∧
      ((∃ z, Executes step (offer true) (move s) z) ↔
        (y.1.2 east remote).1.x + (y.1.2 east remote).2.r ≠ 0) ∧
      ((∃ z, Executes step (offer false) (move s) z) ↔
        (y.1.2 east remote).1.x - (y.1.2 east remote).2.r ≠ 0) := by
  intro u v
  have eq : u.append v = flight := rfl
  have chain : Executes step (u.append v) s (move s) := by rw [eq]; exact motion s
  obtain ⟨y,first,last⟩ := (executes_append step u v s (move s)).mp chain
  have f : y.1.2 = four (input a) := by
    rw [← h]
    change Executes step (.cons Pre128.t0 (.cons Pre128.t1
      (.cons Pre128.t2 (.single Pre128.t0)))) s y at first
    obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,e⟩ := first
    cases e
    rfl
  have pos : (move s).1.2 = arrived a := congrArg six h
  refine ⟨eq,y,first,last,f,?_,?_⟩
  · rw [f,reference]
  · rw [f]
    exact readsSum (move s) a pos

/-- At launch, before even one intervening tick, the two histories already
differ on a common future with a seven-key budget. -/
theorem beforeMix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a d : Bool) :
    let x := FirstPairRecord.start site b named83
    let w := prepare.append (get site a)
    let y := launch a named83
    Executes step w x y ∧ full C hr y ∧ y.1.2 = input a ∧ charge w = seven ∧
    (∀ ε, bill86 ε w = 7 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 7 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,w.append (flight.append (get site d))⟩ ↔
      d = a ∧ 7 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (seven ∪ charge u) ≤ cap C gTwo := by
  intro x w y
  have tr := transport C hc hr b a named83
  have ex : Executes step w x y := link (commonStart C hc hr b).1 tr.1
  have task : full C hr y := fullPut (fullSource C hr named83) site a
  have cost : charge w = seven := by
    rw [show w = prepare.append (get site a) from rfl,charge_append,setupCost,checkCost]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (carried a))
  have p := price C x y w ex seven cost 7 sevenCount
  refine ⟨ex,task,tr.2.1,cost,p.1,p.2.1,?_,p.2.2⟩
  rw [← Word.append_assoc]
  exact (offered C hc hr b a d).2.2

end Seeker.Relative225
