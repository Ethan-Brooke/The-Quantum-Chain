/-
name: APFSeeker_finite_families_do_not_fix_an_extension_that_is_only_linear_in_the_run
title: Finite families do not fix an extension that is only linear in the run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: A competing extension agrees on every finite prepared family and every inserted matrix but differs on an unattained half unit.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_numbers_recovered_from_bills_turn_with_the_rings_and_give_the_two_ended_reading_for_every_run

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

variable (δ : NNReal) (hd : 0 < δ)
include hd

/-- Finite repetitions only yield Gaussian integral real parts. -/
theorem integral (j : Rd n) (P : List (Outs n)) (r : Fin n) :
    ∃ z : ℤ, (recovered δ j P r).re = (z : ℝ) := by
  rw [identify δ hd]
  induction P with
  | nil => exact ⟨0, by simp [famNum]⟩
  | cons p P ih =>
    obtain ⟨z, hz⟩ := ih
    rw [famNum_cons, Pi.add_apply, Complex.add_re, hz]
    have h : ∃ a : ℤ, (phases p r).re = (a : ℝ) := by
      cases ha : p (r,false) <;> cases hb : p (r,true)
      · exact ⟨1, by simp [phases, ha, hb, ph]⟩
      · exact ⟨0, by simp [phases, ha, hb, ph]⟩
      · exact ⟨0, by simp [phases, ha, hb, ph]⟩
      · exact ⟨-1, by simp [phases, ha, hb, ph]⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨a + z, by rw [ha, Int.cast_add]⟩

/-- Even all family bills, with every inserted matrix and every test, fail to fix
an arbitrary extension. This counterexample remains linear in the inserted map. -/
theorem limit (j : Rd n) :
    ∃ A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
      (∀ P : List (Outs n), ∀ y, A (recovered δ j P) y = twoEnded (recovered δ j P) y) ∧
      ∃ x y, A x y (1 : Matrix (Fin n) (Fin n) ℂ) ≠ twoEnded x y 1 := by
  classical
  let A := fun (x y : Fin n → ℂ) =>
    if ∃ z : ℤ, (x j.1).re = (z : ℝ) then twoEnded x y else 0
  refine ⟨A, ?_, ?_⟩
  · intro P y
    exact if_pos (integral δ hd j P j.1)
  · let x : Fin n → ℂ := fun _ => ⟨1 / 2, 0⟩
    let y : Fin n → ℂ := fun _ => 1
    refine ⟨x, y, ?_⟩
    have hx : ¬ ∃ z : ℤ, (x j.1).re = (z : ℝ) := by
      rintro ⟨z, hz⟩
      change (1 : ℝ) / 2 = (z : ℝ) at hz
      have h : 2 * z = 1 := by exact_mod_cast (show 2 * (z : ℝ) = 1 by linarith)
      omega
    have hn : 0 < n := Nat.zero_lt_of_lt j.1.isLt
    unfold A
    rw [if_neg hx]
    simp [twoEnded, dotProduct, x, y, Complex.re_sum]
    positivity

end Seeker.Bill367
