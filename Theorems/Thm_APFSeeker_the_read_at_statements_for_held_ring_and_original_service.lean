/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_read_at_statements_for_held_ring_and_original_service
title: Read at in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, ReadAt138.lean and its original source and build records.
statement: Exact positive admission, full task on each successful execution and the whole three-key bill of an arbitrary cell test following a completed original prefix.
-/
import Theorems.Thm_APFSeeker_the_guard_statements_for_held_ring_and_original_service

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Families090 (cellTest90 cellTestRuns90)

open Seeker.Price086 (bill86)

open Seeker.Return (satisfies)

open LawsOfForm (value)

namespace Seeker.Guard138

/-- Exact positive admission, full task on each successful execution and the whole three-key bill of
an arbitrary cell test following a completed original prefix. -/
theorem readAt {x s : Room} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (w : Word Fr gTwo gTwo) (j : Fin 18) (served : Executes step w x s)
    (paid : charge w = keys) (own : ∀ i, value (s.2.1 i) = true) (met : satisfies C hr s) :
    let trial : Word Fr gTwo gTwo := w.append (cellTest90 j)
    (InClass C gTwo x ⟨gTwo,trial⟩ ↔ value (s.2.2 j) = true) ∧ charge trial = keys ∧
    (∀ ε, bill86 ε trial = 3*ε) ∧
    (∀ z, Executes step trial x z →
      satisfies C hr z ∧ ∀ {h : Ctx} (u : Word Fr gTwo h),
        InClass C gTwo x ⟨h,trial.append u⟩ ↔
        (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro trial
  obtain ⟨tested,price,bill⟩ := appendTest C hc j w served paid
  refine ⟨tested.trans (cellTestRuns90 C s j), price,bill,?_⟩
  intro z go
  obtain ⟨t,pre,last⟩ := (executes_append step _ _ _ _).mp go
  have same := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ served)
  subst t
  refine ⟨taskAfterTest C hr j own met last,?_⟩
  intro h u
  have cTrial : charge trial = keys := price
  exact (Seeker.Close124.fitsAfter C trial go u).trans (by rw [cTrial])

end Seeker.Guard138
