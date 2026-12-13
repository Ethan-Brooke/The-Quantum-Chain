/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_original_transport_statements_for_held_ring_and_original_service
title: Original transport in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, OriginalTransport138.lean and its original source and build records.
statement: The original named prefixes realize the calibration interventions. Even a single output of the native relay, in its direct two-port reading, cannot be read this way on both. The full prefix and suffix admission/bill statement is SharedSuffix138.named.
-/
import Theorems.Thm_APFSeeker_the_ring_response_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

open APFOne APFPaper1.Continuation Matrix

open Seeker.Knock132 (after)

open Seeker.Domain089 (afterService89 context89)

open Seeker.Pair083 (named83)

open Seeker.RingResponse138 (reading relay)

open APFPaper5.K1.SideAndRing (held)

namespace Seeker.OriginalTransport138

/-- A single physical field read after the same successful word on the two prepared rooms
    cannot have a nonzero coefficient for the changed held-ring coordinate. The interpreter
    uses the genuine partial step relation. Marks, continuations, and full rooms can differ. -/
theorem coefficientZero {t : Ctx} (w : Word Fr gTwo t) (s : Dispatch.Room)
    (k r : Fin 2) (h : held (context89 s.2 k)) {y z : St t}
    (bare : Executes step w s y) (turned : Executes step w (after k s) z)
    (d : APFPaper6.TiedGrid.St → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (atBase : d y.1 = (A *ᵥ reading s.2) r)
    (atTurn : d z.1 = (A *ᵥ reading (Knock132.afterMem k s.2)) r) : A r k = 0 := by
  apply (RingResponse138.zeroIffUnchanged A s.2 k r h).mpr
  have hg := WordGrid138.sameGrid w (show s.1 = (after k s).1 from rfl) bare turned
  exact atTurn.symm.trans ((congrArg d hg.symm).trans atBase)

/-- The original named prefixes realize the calibration interventions. Even a single output
    of the native relay, in its direct two-port reading, cannot be read this way on both.
    The full prefix and suffix admission/bill statement is SharedSuffix138.named. -/
theorem namedRelay (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    {t : Ctx} (w : Word Fr gTwo t) {y z : St t}
    (bare : Executes step w (afterService89 named83) y)
    (turned : Executes step w (after 0 (afterService89 named83)) z) :
    let s := afterService89 named83
    HeldGrid138.OriginalRun C hr b 0 ∧
      ∀ r : Fin 2, ¬ ∃ d : APFPaper6.TiedGrid.St → ℂ,
        d y.1 = (relay *ᵥ reading s.2) r ∧
        d z.1 = (relay *ᵥ reading (Knock132.afterMem 0 s.2)) r := by
  intro s
  have full := Knock132.named C hc hr b 0
  refine ⟨full, ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,both,_⟩ := full
  rintro r ⟨d, hb, ht⟩
  have hz := coefficientZero w s 0 r (both 0) bare turned d relay hb ht
  fin_cases r <;> exact (one_ne_zero : (1 : ℂ) ≠ 0) hz

end Seeker.OriginalTransport138
