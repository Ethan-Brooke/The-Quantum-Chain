/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_either_fresh_port_records_the_actual_relative_sign_with_a_whole_eight_key_bill
title: The fresh positive write records the selected relative sign with both full tasks at eight keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: The fresh positive write records the selected relative sign with both full tasks at eight keys. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_common_test_of_the_fresh_port_reads_the_relative_sign_on_the_actual_arrivals
import Theorems.Thm_APFSeeker_the_common_seven_key_preparation_and_each_flight_keep_the_original_trial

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

private theorem criteria (C : NNReal) (x s : Room) (a d : Bool)
    (ex : Executes step (path a) x s) (f : s.1.2 = arrived a)
    (empty : x.1.1 (addr (port d) d) = false) :
    s.1.1 (addr (port d) d) = false ∧
    (InClass C gTwo x ⟨gTwo,tested a d⟩ ↔ d = a ∧ 8 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,(path a).append (get site d)⟩ ↔ d = a ∧ 7 ≤ cap C gTwo) := by
  have fresh : s.1.1 (addr (port d) d) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [First224.bookLaw (path a) ex (addr (port d) d),empty,pathCost] at h
    exact Or.elim h (by decide : false = true → False) (newAddress d)
  refine ⟨fresh,?_,?_⟩
  · rw [tested,Close124.fitsAfter C (path a) ex,detect _ a d f]
    rw [← charge_append]
    change (d = a ∧ calibration gTwo (charge (tested a d)) ≤ _) ↔ _
    rw [testCost,eightCount]
  · rw [Close124.fitsAfter C (path a) ex,rerecord _ a d f,pathCost,checkCost,
      Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (carried d)),sevenCount]

theorem offered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a d : Bool) :
    let x := FirstPairRecord.start site b named83
    let s := stop a named83
    s.1.1 (addr (port d) d) = false ∧
    (InClass C gTwo x ⟨gTwo,tested a d⟩ ↔ d = a ∧ 8 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,(path a).append (get site d)⟩ ↔ d = a ∧ 7 ≤ cap C gTwo) := by
  intro x s
  have r := journey C hc hr b a
  exact criteria C x s a d r.1 r.2.2.1 rfl

theorem recorded (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := result a a named83
    let w := tested a a
    Executes step w x y ∧ full C hr y ∧
    y.1.1 (addr (port a) a) = true ∧
    Executes step (Word.single (rd (port a) a)) y y ∧
    charge w = eight a ∧ (∀ ε, bill86 ε w = 8 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 8 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (eight a ∪ charge u) ≤ cap C gTwo := by
  intro x y w
  have r := journey C hc hr b a
  have ok := sample (stop a named83) a r.2.2.1
  have ex : Executes step w x y := link r.1 ok.1
  have met : full C hr y := fullPut r.2.1 (port a) a
  have on : y.1.1 (addr (port a) a) = true := ok.2
  exact ⟨ex,met,on,⟨y,⟨on,rfl⟩,rfl⟩,testCost a a,
    price C x y w ex (eight a) (testCost a a) 8 (eightCount a)⟩

end Seeker.Relative225
