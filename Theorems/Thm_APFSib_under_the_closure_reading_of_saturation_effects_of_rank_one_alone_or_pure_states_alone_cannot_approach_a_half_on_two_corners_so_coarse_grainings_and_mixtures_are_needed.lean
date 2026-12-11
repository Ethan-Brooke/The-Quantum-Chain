/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_under_the_closure_reading_of_saturation_effects_of_rank_one_alone_or_pure_states_alone_cannot_approach_a_half_on_two_corners_so_coarse_grainings_and_mixtures_are_needed
title: Under the closure reading of saturation, a fragment whose effects are all of rank one, or whose states are all pure, fails it at every rank of two or more: neither comes near the matrix that is a half on two corners and nought elsewhere; so the bridge needs coarse-grained effects and mixed states
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"
 (Amendment F, item 3 of Sib's half: saturation under the closure reading; "states need mixtures, since the world
 gives only pure states at a place. That gap is to be named"). The builder's row 104 (the sound target) and row 107
 (KSaturationClosure, pass 280).
status: Theorems about the SUPPLIED target, for any fragment. No world is named.
statement: in words.
 1. A diagonal matrix with real entries that are not negative is positive.
 2. A matrix of the form t times the conjugate of u at a times u at b, with t real, has its two by two minor at
    any two corners nought: rank one.
 3. At every rank of two or more, the matrix that is a half on the first two corners and nought elsewhere is a
    positive contraction and a density matrix.
 4. No matrix whose minor at the first two corners is nought comes nearer than an eighth to it, entry by entry.
 5. So a fragment whose effects all have that minor nought fails the effect part of KSaturationClosure, and one
    whose states all have it nought fails the state part.
 6. Effects that are one word followed by one making, weighed as a multiple of a row times its adjoint, and
    states that are one number at a place, are of that kind. So the bridge at one place needs coarse-grained
    effects, sums of outcomes, and mixed states, if the closure reading is to be met.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading

set_option autoImplicit false

open APFTarget

namespace APFSib.Saturation

/-- 1. A diagonal matrix with real entries that are not negative is positive. -/
theorem pos_diagonal {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, (d i).im = 0 ∧ 0 ≤ (d i).re) :
    Pos (Matrix.diagonal d) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      apply Complex.ext <;> simp [(hd i).1]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · have e : ∀ i, (∑ j, star (v i) * Matrix.diagonal d i j * v j) = star (v i) * d i * v i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
      · intro h
        exact absurd (Finset.mem_univ i) h
    simp only [e]
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    have hdi : d i = ((d i).re : ℂ) := Complex.ext (by simp) (by simp [(hd i).1])
    rw [hdi]
    have : star (v i) * ((d i).re : ℂ) * v i = ((d i).re : ℂ) * ((Complex.normSq (v i) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [Complex.star_def]
      ring
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hd i).2 (Complex.normSq_nonneg _)

/-- 2. A multiple of a row times its adjoint has its two by two minor nought: it is of rank one. -/
theorem rank_one_minor {n : ℕ} (t : ℝ) (u : Fin n → ℂ) (a b : Fin n) :
    ((t : ℂ) * (star (u a) * u a)).re * ((t : ℂ) * (star (u b) * u b)).re =
      Complex.normSq ((t : ℂ) * (star (u a) * u b)) := by
  have ha : star (u a) * u a = ((Complex.normSq (u a) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hb : star (u b) * u b = ((Complex.normSq (u b) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [ha, hb, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [Complex.star_def, Complex.normSq_conj]
  ring

/-- 3. The half on the first two corners is a positive contraction. -/
theorem half_on_two_corners_is_a_positive_contraction {n : ℕ} (i0 i1 : Fin n) :
    PosContraction (Matrix.diagonal (fun i => if i = i0 ∨ i = i1 then (1 / 2 : ℂ) else 0)) := by
  refine ⟨pos_diagonal _ (fun i => ?_), ?_⟩
  · split_ifs
    · exact ⟨by simp, by norm_num⟩
    · exact ⟨by simp, by simp⟩
  · have e : (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal (fun i => if i = i0 ∨ i = i1 then (1 / 2 : ℂ) else 0) =
        Matrix.diagonal (fun i => 1 - if i = i0 ∨ i = i1 then (1 / 2 : ℂ) else 0) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [e]
    refine pos_diagonal _ (fun i => ?_)
    split_ifs
    · exact ⟨by simp, by norm_num⟩
    · exact ⟨by simp, by simp⟩

/-- 3. At two distinct corners, the half on them is a density matrix. -/
theorem half_on_two_corners_is_a_density {n : ℕ} (i0 i1 : Fin n) (h : i0 ≠ i1) :
    Density (Matrix.diagonal (fun i => if i = i0 ∨ i = i1 then (1 / 2 : ℂ) else 0)) := by
  refine ⟨(half_on_two_corners_is_a_positive_contraction i0 i1).1, ?_⟩
  unfold tr
  simp only [Matrix.diagonal_apply_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hc : (Finset.univ.filter (fun i : Fin n => i = i0 ∨ i = i1)) = {i0, i1} := by
    ext i; simp
  rw [hc, Finset.card_pair h]
  norm_num

/-- 4. A matrix of rank one at the first two corners does not come nearer than an eighth to the half on them. -/
theorem rank_one_is_not_near_the_half {n : ℕ} (i0 i1 : Fin n) (h : i0 ≠ i1) (M : Matrix (Fin n) (Fin n) ℂ)
    (hrk : (M i0 i0).re * (M i1 i1).re = Complex.normSq (M i0 i1)) :
    ¬ Near (1 / 8) M (Matrix.diagonal (fun i => if i = i0 ∨ i = i1 then (1 / 2 : ℂ) else 0)) := by
  intro hn
  have h00 := (hn i0 i0).1
  have h11 := (hn i1 i1).1
  have h01r := (hn i0 i1).1
  have h01i := (hn i0 i1).2
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h, true_or, or_true, if_true,
    sub_zero] at h00 h11 h01r h01i
  rw [Complex.sub_re] at h00 h11
  norm_num at h00 h11
  rw [abs_lt] at h00 h11 h01r h01i
  rw [Complex.normSq_apply] at hrk
  have a0 : 3 / 8 < (M i0 i0).re := by linarith [h00.1]
  have a1 : 3 / 8 < (M i1 i1).re := by linarith [h11.1]
  have p : 9 / 64 < (M i0 i0).re * (M i1 i1).re := by nlinarith
  have q1 : (M i0 i1).re * (M i0 i1).re < 1 / 64 := by nlinarith [h01r.1, h01r.2]
  have q2 : (M i0 i1).im * (M i0 i1).im < 1 / 64 := by nlinarith [h01i.1, h01i.2]
  linarith

/-- 5. A fragment whose effects are all of rank one at the first two corners fails the closure reading. -/
theorem effects_of_rank_one_alone_fail_the_closure_reading {F : Fragment} (R : SoundRep F) (h2 : 2 ≤ R.n)
    (hrk : ∀ x, (R.e x ⟨0, by omega⟩ ⟨0, by omega⟩).re * (R.e x ⟨1, by omega⟩ ⟨1, by omega⟩).re =
      Complex.normSq (R.e x ⟨0, by omega⟩ ⟨1, by omega⟩)) :
    ¬ KSaturationClosure R := by
  intro hK
  have hne : (⟨0, by omega⟩ : Fin R.n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨x, hx⟩ := hK.1 _ (half_on_two_corners_is_a_positive_contraction ⟨0, by omega⟩ ⟨1, by omega⟩)
    (1 / 8) (by norm_num)
  exact rank_one_is_not_near_the_half _ _ hne (R.e x) (hrk x) hx

/-- 5. A fragment whose states are all pure at the first two corners fails the closure reading. -/
theorem pure_states_alone_fail_the_closure_reading {F : Fragment} (R : SoundRep F) (h2 : 2 ≤ R.n)
    (hrk : ∀ s, (R.ρ s ⟨0, by omega⟩ ⟨0, by omega⟩).re * (R.ρ s ⟨1, by omega⟩ ⟨1, by omega⟩).re =
      Complex.normSq (R.ρ s ⟨0, by omega⟩ ⟨1, by omega⟩)) :
    ¬ KSaturationClosure R := by
  intro hK
  have hne : (⟨0, by omega⟩ : Fin R.n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨s, hs⟩ := hK.2.1 _ (half_on_two_corners_is_a_density _ _ hne) (1 / 8) (by norm_num)
  exact rank_one_is_not_near_the_half _ _ hne (R.ρ s) (hrk s) hs

/-- 6. In particular, effects that are each a real multiple of a row times its adjoint fail it. -/
theorem effects_from_one_row_each_fail_the_closure_reading {F : Fragment} (R : SoundRep F) (h2 : 2 ≤ R.n)
    (w : F.Ef → ℝ) (u : F.Ef → Fin R.n → ℂ)
    (hE : ∀ x i j, R.e x i j = (w x : ℂ) * (star (u x i) * u x j)) :
    ¬ KSaturationClosure R :=
  effects_of_rank_one_alone_fail_the_closure_reading R h2 (fun x => by
    rw [hE, hE, hE]; exact rank_one_minor (w x) (u x) _ _)

/-- 6. And states that are each a real multiple of a vector times its adjoint fail it. -/
theorem states_from_one_vector_each_fail_the_closure_reading {F : Fragment} (R : SoundRep F) (h2 : 2 ≤ R.n)
    (w : F.St → ℝ) (u : F.St → Fin R.n → ℂ)
    (hρ : ∀ s i j, R.ρ s i j = (w s : ℂ) * (star (u s i) * u s j)) :
    ¬ KSaturationClosure R :=
  pure_states_alone_fail_the_closure_reading R h2 (fun s => by
    rw [hρ, hρ, hρ]; exact rank_one_minor (w s) (u s) _ _)

end APFSib.Saturation
