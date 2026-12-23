/-
name: APFBuilder_read_in_the_one_order_a_knock_turns_forward_and_a_two_ended_score_is_turned_forward_at_one_end_and_back_at_the_other
title: Read in the one order a knock turns forward, and a two-ended score is turned forward at one end and back at the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Read in the one order, a knock turns what is read forward; read in the other order it turns it back.
 2. The two-ended amplitude is turned forward by a knock of the number going in, and back by a knock of the number read
    against it; its real part is the score, and a knock moves some score.
 3. A real number has no quarter turn.
note: So a clause that every raw reading turns forward is false of the two-ended scores (MSG 582, 583). It is said of the joint only. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TwoOutputsReadInOneOrderOrTheOtherAndTheTwoEndedAmplitude

set_option autoImplicit false

namespace Builder.FrameWording582

open Matrix

/-- Read in the one order, the knock turns what is read forward. -/
theorem in_order_turns_forward (z : GaussianInt) : inOrder (iG * z) = iG * inOrder z := by
  ext <;> simp [inOrder, iG]

/-- Read in the other order, it turns it back. -/
theorem swapped_turns_back (z : GaussianInt) : swapped (iG * z) = -(iG * swapped z) := by
  ext <;> simp [swapped, iG]

/-- So on one occupant the forward clause picks the one order: it gives record 200's sentence there. -/
theorem forward_excludes_the_swapped_order :
    ¬ ∀ z : GaussianInt, swapped (iG * z) = iG * swapped z := by
  intro h
  have := congrArg Zsqrtd.re (h 1)
  norm_num [swapped, iG] at this

theorem the_score_is_its_real_part {n : ℕ} (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    APFSib.K2Readout.twoEnded x y M = (amp x y M).re := rfl

/-- The knock of the number going in turns the amplitude forward. -/
theorem the_in_end_turns_forward {n : ℕ} (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    amp (Complex.I • x) y M = Complex.I * amp x y M := by
  simp [amp, mulVec_smul, dotProduct_smul]

/-- The knock of the number read against turns it back. -/
theorem the_out_end_turns_back {n : ℕ} (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    amp x (Complex.I • y) M = -(Complex.I * amp x y M) := by
  have e : star (Complex.I • y) = (-Complex.I) • star y := by
    funext j; simp
  rw [amp, e, smul_dotProduct, amp]
  simp

/-- The knock moves the score itself. -/
theorem the_knock_moves_a_score :
    APFSib.K2Readout.twoEnded (n := 1) (Complex.I • (fun _ => 1)) (fun _ => 1) 1
      ≠ APFSib.K2Readout.twoEnded (n := 1) (fun _ => 1) (fun _ => 1) 1 := by
  simp [APFSib.K2Readout.twoEnded, dotProduct]

/-- And one real number has no quarter turn: no linear step done twice is the reverse. -/
theorem a_real_number_has_no_quarter_turn : ¬ ∃ T : ℝ →ₗ[ℝ] ℝ, ∀ r, T (T r) = -r := by
  rintro ⟨T, hT⟩
  have h1 : ∀ r, T r = r * T 1 := fun r => by
    have := T.map_smul r 1
    simpa using this
  have h := hT 1
  rw [h1 (T 1)] at h
  nlinarith [mul_self_nonneg (T 1)]

end Builder.FrameWording582
