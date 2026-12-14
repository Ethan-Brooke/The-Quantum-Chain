/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_tally_effect_statements_for_original_field_and_joint_readings
title: Tally effect in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, TallyEffect141.lean and its original source and build records.
statement: At a zero denominator every pair with nonzero first entry has the same reading as the north pole.
-/
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies
import Definitions.Def_APFOccupant_TheWholeDrawnOverCallingSaidOfTheWholeReadingThroughTheNumberHeldWaysAtEpsilonEachAndTheRatioOfTwoRings

set_option autoImplicit false

namespace Seeker.TallyEffect141

open APFSib.K2OnTallies APFOccupant.AnyRings APFOccupant.ScaleReading

/-- Common-denominator cancellation using the original normalized effect on Gaussian-integer vectors. -/
theorem sameEffect (x y : Fin 2 → GaussianInt) (E : Matrix (Fin 2) (Fin 2) GaussianInt)
    (hx : x 1 ≠ 0) (hy : y 1 ≠ 0)
    (h : (x 0 : ℂ) / (x 1 : ℂ) = (y 0 : ℂ) / (y 1 : ℂ)) :
    readQ x E = readQ y E := by
  have hxy : x 0 * y 1 = y 0 * x 1 := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
    exact (div_eq_div_iff (by simpa using hx) (by simpa using hy)).mp h
  have common : (y 1) • x = (x 1) • y := by
    funext k
    change y 1 * x k = x 1 * y k
    fin_cases k
    · change y 1 * x 0 = x 1 * y 0
      exact (mul_comm _ _).trans (hxy.trans (mul_comm _ _))
    · apply mul_comm
  calc
    readQ x E = readQ (y 1 • x) E :=
      (the_ratio_reading_is_blind_to_a_common_factor _ hy _ _).symm
    _ = readQ (x 1 • y) E := congrArg (fun v => readQ v E) common
    _ = readQ y E := the_ratio_reading_is_blind_to_a_common_factor _ hx _ _

/-- On the original two-ring tally ratio's finite chart, every fixed Sib 408 effect factors. -/
theorem actualFactor (E : Matrix (Fin 2) (Fin 2) GaussianInt) :
    ∃ f : ℂ → ℚ, ∀ t : WayN 2 → ℤ, numN t 1 ≠ 0 → readQ (numN t) E = f (ratioOfTwo t) := by
  classical
  let hit (z : ℂ) := ∃ t : WayN 2 → ℤ, numN t 1 ≠ 0 ∧ ratioOfTwo t = z
  refine ⟨fun z => if h : hit z then readQ (numN (Classical.choose h)) E else 0, ?_⟩
  intro t ht
  have h : hit (ratioOfTwo t) := ⟨t, ht, rfl⟩
  simp only [dif_pos h]
  obtain ⟨hc, he⟩ := Classical.choose_spec h
  exact sameEffect (numN t) (numN (Classical.choose h)) E ht hc he.symm

/-- At a zero denominator every pair with nonzero first entry has the same reading as the north pole. -/
theorem pole (x : Fin 2 → GaussianInt) (E : Matrix (Fin 2) (Fin 2) GaussianInt)
    (hx : x 0 ≠ 0) (h1 : x 1 = 0) :
    readQ x E = readQ (fun k => if k = 0 then 1 else 0) E := by
  let p : Fin 2 → GaussianInt := fun k => if k = 0 then 1 else 0
  have he : x 0 • p = x := by
    funext k
    change x 0 * (if k = 0 then 1 else 0) = x k
    fin_cases k <;> simp [h1]
  simpa only [he] using the_ratio_reading_is_blind_to_a_common_factor (x 0) hx p E

end Seeker.TallyEffect141
