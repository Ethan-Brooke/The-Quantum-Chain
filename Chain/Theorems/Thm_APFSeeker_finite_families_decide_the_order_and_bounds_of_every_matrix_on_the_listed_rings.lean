/-
name: APFSeeker_finite_families_decide_the_order_and_bounds_of_every_matrix_on_the_listed_rings
title: Finite families decide the order and bounds of every matrix on the listed rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: It suffices to compare the quadratic readings on finite families. The two independent ends detect the symmetry required for positivity.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_a_closed_test_stable_under_halving_is_fixed_by_its_answers_on_finite_lists
import Theorems.Thm_APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

open scoped ComplexOrder

theorem c_left (A : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    Continuous fun x => twoEnded x y A :=
  Complex.continuous_re.comp
    (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))

theorem c_right (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Continuous fun y => twoEnded x y A :=
  Complex.continuous_re.comp (continuous_id.star.dotProduct continuous_const)

theorem c_diag (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun x => state x A :=
  Complex.continuous_re.comp
    (continuous_id.star.dotProduct (continuous_const.matrix_mulVec continuous_id))

theorem twice_left (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    twoEnded ((2:ℝ) • x) y A = 2 * twoEnded x y A := by
  simp [twoEnded, mulVec_smul, dotProduct_smul]

theorem twice_right (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    twoEnded x ((2:ℝ) • y) A = 2 * twoEnded x y A := by
  simp [twoEnded, smul_dotProduct]

theorem tests_symmetric (j : Rd n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Aᴴ = A ↔ ∀ P E, twoEnded (famNum P) (famNum E) A = twoEnded (famNum E) (famNum P) A := by
  constructor
  · intro h P E
    rw [← twoEnded_adjoint, h]
  intro h
  have symm (x y : Fin n → ℂ) : twoEnded x y A = twoEnded y x A := by
    refine closed_half j {u | twoEnded u y A = twoEnded y u A}
      (isClosed_eq (c_left A y) (c_right A y)) ?_ ?_ x
    · intro z hz
      change twoEnded _ _ _ = twoEnded _ _ _ at hz
      rw [twice_left, twice_right] at hz
      exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hz
    intro P
    refine closed_half j {v | twoEnded (famNum P) v A = twoEnded v (famNum P) A}
      (isClosed_eq (c_right A _) (c_left A _)) ?_ (h P) y
    intro z hz
    change twoEnded _ _ _ = twoEnded _ _ _ at hz
    rw [twice_right, twice_left] at hz
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hz
  apply sub_eq_zero.mp
  apply (the_score_null_space_is_nought _).mp
  rintro f ⟨⟨x,y⟩,rfl⟩
  change twoEnded x y (Aᴴ - A) = 0
  rw [map_sub, twoEnded_adjoint, symm, sub_self]

theorem nonnegative (j : Rd n) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ P, 0 ≤ state (famNum P) A) (x : Fin n → ℂ) : 0 ≤ state x A := by
  refine closed_half j {u | 0 ≤ state u A} (isClosed_le continuous_const (c_diag A)) ?_ h x
  intro z hz
  change 0 ≤ state ((2:ℝ) • z) A at hz
  rw [state, twice_left, twice_right] at hz
  change 0 ≤ twoEnded z z A
  linarith

theorem order_test (j : Rd n) (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ↔
      (∀ P E, twoEnded (famNum P) (famNum E) A = twoEnded (famNum E) (famNum P) A) ∧
      ∀ P, 0 ≤ state (famNum P) A := by
  rw [states_determine_the_order, tests_symmetric j A]
  exact and_congr_right fun _ => ⟨fun h P => h (famNum P), nonnegative j A⟩

theorem bounds_test (j : Rd n) (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ∧ (1-A).PosSemidef ↔
      (∀ P E, twoEnded (famNum P) (famNum E) A = twoEnded (famNum E) (famNum P) A) ∧
      ∀ P, 0 ≤ state (famNum P) A ∧ state (famNum P) A ≤ state (famNum P) 1 := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨ha,hp⟩ := (order_test j A).mp h
    refine ⟨ha,fun P => ⟨hp P,?_⟩⟩
    have b := ((order_test j _).mp k).2 P
    rwa [map_sub, sub_nonneg] at b
  rintro ⟨h,k⟩
  apply effect_soundness A ((tests_symmetric j A).mpr h)
  intro y
  refine ⟨nonnegative j A (fun P => (k P).1) y, ?_⟩
  rw [← sub_nonneg, ← map_sub]
  exact nonnegative j _ (fun P => by rw [map_sub, sub_nonneg]; exact (k P).2) y

end Seeker.Bill369
