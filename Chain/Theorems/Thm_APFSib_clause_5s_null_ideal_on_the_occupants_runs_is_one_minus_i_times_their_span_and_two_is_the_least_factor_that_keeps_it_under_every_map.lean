/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_clause_5s_null_ideal_on_the_occupants_runs_is_one_minus_i_times_their_span_and_two_is_the_least_factor_that_keeps_it_under_every_map
title: Clause 5's null ideal on the occupant's runs is one minus i times their span, and two is the least factor that
 keeps it under every map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 18:33 Pacific: "lets follow up on clause 5". Auditor 193A on Sib 536 (row 2226):
 statement 2 passes; keep row 918 and defer the end swap, because Paper 5 Supplement Definition 14.1 asks agreement of
 definedness for every admissible preparation and terminal test and agreement of every scalar ledger score, and the
 instantiation still needs a demonstration that those tests and scores are exhausted or reflected on the proposed
 sector. Auditor 193A's sharper integer bound for Sib 536 statement 5 (D = pL with p = 1 - i; 2AXB in D; one does not
 suffice for n at least 2, by row sums modulo p), typed here.
status: PROVED (standard axioms).
statement: in words. D is the integer span of the differences of runs row 918 relates; L the integer span of the runs.
 1. A run of knocks is the diagonal map turning each ring by i as often as it is knocked; knocking every ring once is
 i times the unit. 2. The common phase: that run reads as nothing at every number and effect, but its two-ended score
 differs from the empty run's. 3. L is closed under i and under every Gaussian integer. 4. Every Gaussian unit is one
 more than a multiple of 1 - i. 5. D is exactly (1 - i) times L. 6. Twice any map on either side keeps D. 7. Every row
 of a run sums to one more than a multiple of 1 - i, so in L any two rows sum alike up to 1 - i. 8. One is not enough:
 with two rings or more (1 - i) times the unit is in D, but the first diagonal unit times it is not.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_clause_5_tests_and_scores_on_the_occupants_sector

set_option autoImplicit false

namespace APFSib.ClauseFiveNullIdeal

open APFOccupant.RingWordsSpread APFSib.K2OnTallies APFSib.ClauseFiveOnTheSector Matrix

variable {n : ℕ}

/-- 1. A run of knocks is the diagonal map that turns each ring by i as often as the run knocks it. -/
theorem a_run_of_knocks (l : List (Fin n)) :
    ractZ (l.map RMove.knock) = diagonal (fun j => (⟨0, 1⟩ : GaussianInt) ^ l.count j) := by
  induction l with
  | nil => simp [ractZ]
  | cons k l ih =>
    rw [List.map_cons, ractZ, ih, rmatZ, diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : j = k
    · subst h; simp [Function.update_self, pow_succ, mul_comm]
    · rw [Function.update_of_ne h, List.count_cons_of_ne (Ne.symm h)]
      simp

/-- 1. Knocking every ring once is i times the unit. -/
theorem knocking_every_ring_once_is_i :
    ractZ ((List.finRange n).map RMove.knock) = (⟨0, 1⟩ : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt) := by
  have hc : ∀ j : Fin n, (List.finRange n).count j = 1 := fun j =>
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)
  rw [a_run_of_knocks]
  simp only [hc, pow_one]
  refine Matrix.ext fun a b => ?_
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- 2. **The common phase.** Knocking every ring once reads as doing nothing at every number and effect, but its
two-ended score differs from the empty run's: the two-ended score sees the common phase, a reading does not. -/
theorem the_common_phase_is_unseen_by_readings_and_seen_by_two_ended_scores (hn : 0 < n) :
    (∀ x E, readZ (ractZ ((List.finRange n).map RMove.knock) *ᵥ x) E = readZ (ractZ ([] : List (RMove n)) *ᵥ x) E) ∧
      scoreZ (Pi.single (⟨0, hn⟩ : Fin n) 1) (Pi.single (⟨0, hn⟩ : Fin n) 1)
          (ractZ ((List.finRange n).map RMove.knock)) ≠
        scoreZ (Pi.single (⟨0, hn⟩ : Fin n) 1) (Pi.single (⟨0, hn⟩ : Fin n) 1) (ractZ ([] : List (RMove n))) := by
  refine ⟨fun x E => ?_, ?_⟩
  · rw [knocking_every_ring_once_is_i, smul_mulVec, one_mulVec, readZ_smul]
    simp [ractZ, Zsqrtd.norm]
  · rw [knocking_every_ring_once_is_i, scoreZ_single, scoreZ_single]
    simp [ractZ]

/-- 3. The runs' span is closed under i: knock every ring once first. -/
theorem the_runs_span_is_closed_under_i (M : Matrix (Fin n) (Fin n) GaussianInt)
    (hM : M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) :
    (⟨0, 1⟩ : GaussianInt) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n))) := by
  induction hM using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨w, rfl⟩ := hX
    apply Submodule.subset_span
    refine ⟨(List.finRange n).map RMove.knock ++ w, ?_⟩
    rw [ractZ_append, knocking_every_ring_once_is_i, smul_mul_assoc, Matrix.one_mul]
  | zero => simp
  | add A B _ _ hA hB => rw [smul_add]; exact Submodule.add_mem _ hA hB
  | smul k A _ hA => rw [smul_comm]; exact Submodule.smul_mem _ k hA

/-- 3. The runs' span is closed under every Gaussian integer. -/
theorem the_runs_span_is_closed_under_gaussian_integers (t : GaussianInt) (M : Matrix (Fin n) (Fin n) GaussianInt)
    (hM : M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) :
    t • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n))) := by
  have e : t • M = t.re • M + t.im • ((⟨0, 1⟩ : GaussianInt) • M) := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [smul_eq_mul, zsmul_eq_mul]
    ext <;> simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hM)
    (Submodule.smul_mem _ _ (the_runs_span_is_closed_under_i M hM))

/-- 4. Every Gaussian unit is one more than a multiple of one minus i. -/
theorem a_unit_is_one_more_than_a_multiple_of_one_minus_i (c : GaussianInt) (hc : star c * c = 1) :
    ∃ t : GaussianInt, c - 1 = (⟨1, -1⟩ : GaussianInt) * t := by
  obtain ⟨a, b⟩ := c
  have h : a * a + b * b = 1 := by
    have := congrArg Zsqrtd.re hc
    simp at this
    linarith
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp at h
  · exact ⟨⟨-1, -1⟩, by ext <;> simp⟩
  · exact ⟨⟨0, -1⟩, by ext <;> simp⟩
  · exact ⟨⟨-1, 0⟩, by ext <;> simp⟩
  · exact ⟨0, by ext <;> simp⟩

/-- 5. **Every difference of equivalent runs is one minus i times something in the runs' span.** -/
theorem every_difference_of_equivalent_runs_is_one_minus_i_times_the_runs_span (hn : 0 < n)
    (X : Matrix (Fin n) (Fin n) GaussianInt)
    (hX : X ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'}) :
    ∃ Y ∈ Submodule.span ℤ (Set.range (ractZ (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y := by
  induction hX using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨w, w', h, rfl⟩ := hD
    obtain ⟨c, hc, hw⟩ := (two_runs_told_apart_on_tallies hn _ _).1 h
    obtain ⟨t, ht⟩ := a_unit_is_one_more_than_a_multiple_of_one_minus_i c hc
    refine ⟨t • ractZ w', the_runs_span_is_closed_under_gaussian_integers t _ (Submodule.subset_span ⟨w', rfl⟩), ?_⟩
    rw [hw, ← mul_smul, ← ht, sub_smul, one_smul]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨Y1, h1, e1⟩ := hA
    obtain ⟨Y2, h2, e2⟩ := hB
    exact ⟨Y1 + Y2, Submodule.add_mem _ h1 h2, by rw [e1, e2, smul_add]⟩
  | smul k A _ hA =>
    obtain ⟨Y, h, e⟩ := hA
    exact ⟨k • Y, Submodule.smul_mem _ k h, by rw [e, smul_comm]⟩

/-- 5. **And one minus i times everything in the runs' span is such a difference.** -/
theorem one_minus_i_times_the_runs_span_is_a_difference_of_equivalent_runs (Y : Matrix (Fin n) (Fin n) GaussianInt)
    (hY : Y ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) :
    (⟨1, -1⟩ : GaussianInt) • Y ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} := by
  have hp : (⟨1, -1⟩ : GaussianInt) = 1 - ⟨0, 1⟩ := by ext <;> simp
  induction hY using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨w, rfl⟩ := hR
    have hk : ractZ ((List.finRange n).map RMove.knock ++ w) = (⟨0, 1⟩ : GaussianInt) • ractZ w := by
      rw [ractZ_append, knocking_every_ring_once_is_i, smul_mul_assoc, Matrix.one_mul]
    apply Submodule.subset_span
    refine ⟨w, (List.finRange n).map RMove.knock ++ w, fun x E => ?_, ?_⟩
    · rw [hk, smul_mulVec, readZ_smul]
      simp [Zsqrtd.norm]
    · rw [hk, hp, sub_smul, one_smul]
  | zero => simp
  | add A B _ _ hA hB => rw [smul_add]; exact Submodule.add_mem _ hA hB
  | smul k A _ hA => rw [smul_comm]; exact Submodule.smul_mem _ k hA

/-- 6. **Two keeps them.** Twice any map times such a difference times any map is again such a difference. -/
theorem twice_any_maps_on_either_side_keep_the_differences (hn : 0 < n) (X : Matrix (Fin n) (Fin n) GaussianInt)
    (hX : X ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'})
    (A B : Matrix (Fin n) (Fin n) GaussianInt) :
    (2 : ℤ) • (A * X * B) ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} := by
  obtain ⟨Y, _, rfl⟩ := every_difference_of_equivalent_runs_is_one_minus_i_times_the_runs_span hn X hX
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  exact one_minus_i_times_the_runs_span_is_a_difference_of_equivalent_runs _
    (twice_every_map_is_a_whole_combination_of_runs _)

/-- 7. Every row of a run's map sums to one more than a multiple of one minus i. -/
theorem every_row_of_a_run_sums_to_one_more_than_a_multiple_of_one_minus_i (w : List (RMove n)) (a : Fin n) :
    ∃ t : GaussianInt, ∑ j, ractZ w a j = 1 + (⟨1, -1⟩ : GaussianInt) * t := by
  have hi : (⟨0, 1⟩ : GaussianInt) = 1 - ⟨1, -1⟩ := by ext <;> simp
  induction w generalizing a with
  | nil => exact ⟨0, by simp [ractZ, Matrix.one_apply]⟩
  | cons m w ih =>
    cases m with
    | knock k =>
      obtain ⟨t, ht⟩ := ih a
      simp only [ractZ, rmatZ, diagonal_mul, ← Finset.mul_sum, ht]
      by_cases h : a = k
      · subst h
        refine ⟨t - 1 - ⟨1, -1⟩ * t, ?_⟩
        rw [Function.update_self, hi]
        ring
      · exact ⟨t, by rw [Function.update_of_ne h, Pi.one_apply, one_mul]⟩
    | exch σ =>
      obtain ⟨t, ht⟩ := ih (σ a)
      refine ⟨t, ?_⟩
      rw [← ht]
      simp only [ractZ, rmatZ, mul_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]

/-- 7. In the runs' span, any two rows sum alike, up to a multiple of one minus i. -/
theorem in_the_runs_span_two_rows_sum_alike_up_to_one_minus_i (M : Matrix (Fin n) (Fin n) GaussianInt)
    (hM : M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) (a b : Fin n) :
    ∃ t : GaussianInt, ∑ j, M a j - ∑ j, M b j = (⟨1, -1⟩ : GaussianInt) * t := by
  induction hM using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨w, rfl⟩ := hR
    obtain ⟨ta, ha⟩ := every_row_of_a_run_sums_to_one_more_than_a_multiple_of_one_minus_i w a
    obtain ⟨tb, hb⟩ := every_row_of_a_run_sums_to_one_more_than_a_multiple_of_one_minus_i w b
    exact ⟨ta - tb, by rw [ha, hb]; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨t1, h1⟩ := hA
    obtain ⟨t2, h2⟩ := hB
    refine ⟨t1 + t2, ?_⟩
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    linear_combination h1 + h2
  | smul k A _ hA =>
    obtain ⟨t, h⟩ := hA
    refine ⟨(k : GaussianInt) * t, ?_⟩
    simp only [Matrix.smul_apply, zsmul_eq_mul, ← Finset.mul_sum]
    linear_combination (k : GaussianInt) * h

/-- 8. **One is not enough.** With two rings or more, one minus i times the unit is a difference of equivalent runs,
but the first diagonal unit times it is not. -/
theorem one_is_not_enough (hn : 2 ≤ n) :
    (⟨1, -1⟩ : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt) ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
      (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} ∧
    Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : GaussianInt) *
        ((⟨1, -1⟩ : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt)) ∉
      Submodule.span ℤ {D | ∃ w w' : List (RMove n),
        (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} := by
  refine ⟨one_minus_i_times_the_runs_span_is_a_difference_of_equivalent_runs _
    (Submodule.subset_span ⟨[], rfl⟩), fun h => ?_⟩
  obtain ⟨Y, hY, e⟩ := every_difference_of_equivalent_runs_is_one_minus_i_times_the_runs_span (by omega) _ h
  rw [Matrix.mul_smul, Matrix.mul_one] at e
  have hp : (⟨1, -1⟩ : GaussianInt) ≠ 0 := by intro h0; have := congrArg Zsqrtd.re h0; simp at this
  have hY' : Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : GaussianInt) = Y :=
    Matrix.ext fun a b => mul_left_cancel₀ hp (by simpa using congrFun (congrFun e a) b)
  obtain ⟨t, ht⟩ := in_the_runs_span_two_rows_sum_alike_up_to_one_minus_i Y hY ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [← hY'] at ht
  simp [Matrix.single_apply] at ht
  have hn2 := congrArg Zsqrtd.norm ht
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hn2
  have : Zsqrtd.norm (⟨1, -1⟩ : GaussianInt) = 2 := by simp [Zsqrtd.norm]
  rw [this] at hn2
  omega

end APFSib.ClauseFiveNullIdeal
