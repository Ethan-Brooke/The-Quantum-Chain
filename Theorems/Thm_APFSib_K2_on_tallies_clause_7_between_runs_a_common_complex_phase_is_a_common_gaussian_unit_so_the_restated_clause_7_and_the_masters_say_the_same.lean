/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_on_tallies_clause_7_between_runs_a_common_complex_phase_is_a_common_gaussian_unit_so_the_restated_clause_7_and_the_masters_say_the_same
title: K2 on tallies, clause 7: between runs a common complex phase is a common Gaussian unit, so the restated
 clause 7 and the master's say the same
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 09:17 ("yes"), to Sib's question of 09:13: add the equivalence to the packet
 as a second theorem file and send a short correction to MSG sib 408. The author had asked at 09:12 whether the
 weakening of clause 7 would be a problem; it is not a weakening. Used: this packet's first theorem file
 (ractZ_map, toComplex_semiconj, two_runs_told_apart_on_tallies); from the master's clause 7 on n rings,
 ract_unitary and two_runs_are_told_apart_by_a_completed_context_iff_they_differ_by_more_than_a_common_phase.
status: PROVED (standard axioms). No definitions.
statement: in words. On n ≥ 1 rings, for two runs w and w':
 1. w's map is a complex phase times w''s exactly when w's map of Gaussian integers is a Gaussian unit (1, i, -1
    or -i) times w''s. Proof: from w = c·w', multiplying by the adjoint of w' (a run's map is unitary) gives c
    times the unit, whose entries are Gaussian integers; so c is one, of norm one.
 2. So the master's clause 7 on n rings and the restated clause 7 have the same left-hand sides: two runs are told
    apart by every complex state and effect exactly when they are told apart at Gaussian-integer numbers and
    effects.
note: What it shows. The restated clause 7 says the same of runs as the master's. MSG sib 408 and Sib's report of
 09:10 called the Gaussian unit a weakening; that was wrong for runs. This comparison file names the master's
 state, by design (statement 2 compares with it); the first theorem file and its end do not. It does not show
 anything of maps that are not runs (a continuous phase family, a general unitary): those are not Gaussian-integer
 maps and are read in the closure. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies
set_option autoImplicit false
namespace APFSib.K2OnTallies
open APFOccupant.RingWordsSpread APFSib.K2Readout Matrix
variable {n : ℕ}

/-- For runs, a common complex phase is a common Gaussian unit. -/
theorem a_common_phase_between_runs_is_a_gaussian_unit (hn : 0 < n) (w w' : List (RMove n)) :
    (∃ c : ℂ, star c * c = 1 ∧ ract w = c • ract w') ↔
      ∃ g : GaussianInt, star g * g = 1 ∧ ractZ w = g • ractZ w' := by
  constructor
  · rintro ⟨c, hc, h⟩
    set g : GaussianInt := (ractZ w * (ractZ w')ᴴ) ⟨0, hn⟩ ⟨0, hn⟩ with hg
    have hU : ract w' * (ract w')ᴴ = 1 := mul_eq_one_comm.mp (ract_unitary w')
    have hcg : GaussianInt.toComplex g = c := by
      have e : (ractZ w * (ractZ w')ᴴ).map GaussianInt.toComplex = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [Matrix.map_mul, conjTranspose_map _ toComplex_semiconj, ractZ_map, ractZ_map, h, smul_mul_assoc, hU]
      have := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
      simpa [hg] using this
    refine ⟨g, ?_, ?_⟩
    · apply GaussianInt.toComplex_injective
      rw [map_mul, toComplex_semiconj g, hcg, map_one, hc]
    · apply Matrix.map_injective GaussianInt.toComplex_injective
      dsimp only
      rw [ractZ_map, h, ← hcg, ← ractZ_map]
      ext a b; simp
  · rintro ⟨g, hg, h⟩
    refine ⟨GaussianInt.toComplex g, ?_, ?_⟩
    · rw [← toComplex_semiconj g, ← map_mul, hg, map_one]
    · rw [← ractZ_map, ← ractZ_map, h]
      ext a b; simp

/-- The restated clause 7 and the master's clause 7 on n rings say the same of every two runs: runs are told apart
by every complex state and effect exactly when they are told apart at Gaussian-integer numbers and effects. -/
theorem the_restated_clause_7_and_the_masters_say_the_same (hn : 0 < n) (w w' : List (RMove n)) :
    (∀ x E, state (ract w *ᵥ x) E = state (ract w' *ᵥ x) E) ↔
      ∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E := by
  rw [two_runs_are_told_apart_by_a_completed_context_iff_they_differ_by_more_than_a_common_phase hn,
    two_runs_told_apart_on_tallies hn, a_common_phase_between_runs_is_a_gaussian_unit hn]

end APFSib.K2OnTallies
