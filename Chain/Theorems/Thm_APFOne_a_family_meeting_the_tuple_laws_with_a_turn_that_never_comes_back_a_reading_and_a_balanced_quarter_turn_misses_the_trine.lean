/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 303, 2026-11-29; not gated, not reviewed)
name: APFOne_a_family_meeting_the_tuple_laws_with_a_turn_that_never_comes_back_a_reading_and_a_balanced_quarter_turn_misses_the_trine
title: A family meeting the tuple laws, with a turn that never comes back, a reading and a balanced quarter turn,
 misses the trine
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task"; 21:10: "Proceed". Sib's MSG_261 (21:09): the split, M4 hers, the form without closure, M5 and M6 this
 seat's. This seat's MSG_262 (21:17). Sib's M1 and M2 (rows 165 and 166), and row 167.
status: Theorems over Sib's tuple laws and this pass's Def. Nothing is derived from the inputs.
statement: in words.
 1. (form_trine, le_of_sq_le, key_ineq) For every positive M of trace one, the trine's vectors are read by M at most
    √3/2 apart: Cauchy–Schwarz, since their Bloch vectors are √3 apart.
 2. (Py_ct, Py_pos, form_im_herm, nsq_trine) The reading's halves are Hermitian and positive; the trine's vectors have
    size one.
 3. (mix_form, mix_mem) Mixtures of unitary turns of members are members.
 4. (double_sum, reading_mem) A reading's output c₁ Py v + c₂ Py(−v), with c₁, c₂ probability tuples, is a member.
 5. (pcf_one, pcf_zero, leaf_in, z_free) The leaf tuples are members; the three-four-five turn never comes back.
 6. (simFam_step_laws) The family meets the tuple step laws, with the turns 1/2 D(z) + 1/2 D(1), the reading along the
    second axis with post vector (1, 0), and the balanced quarter turn ymatR.
 7. (form_outer, trine_pcf, trine_sum, trine_score) The trine is a POVM and scores 2.
 8. (trine_not_near) No member comes as near as 1/100 to the trine at every outcome, so the trine is not among the tuples
    the family comes near.
 9. (tuple_laws_alone_miss_the_trine) Some family meets TupLaws and misses the trine: the tuples simFam comes near.
note: This is M5, the no-go, of Sib's plan: with turns, readings and quarter turns alone, the trine is out of reach.
 The bound is the projective-simulability bound of Oszmaniec et al., PRL 119 190501 (2017), for this one witness. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTrinesVectorsAndEffectsItsScoreOfAThreeOutcomeTupleAndTheFamilyOfPOVMsWhoseScoreAfterEveryTurnIsAtMostOnePlusHalfRootThree
import Theorems.Thm_APFOne_the_tuple_laws_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation
import Theorems.Thm_APFSib_the_three_four_five_turn_never_comes_back_so_its_counts_reach_every_relation_from_nought_to_one_to_any_fineness_in_whole_numbers

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple
open scoped ComplexConjugate

namespace APFOne.NoGo

theorem form_trine (M : M2) (hH : Mᴴ = M) :
    (form M (trineVec 0)).re = (M 0 0).re ∧
    (form M (trineVec 1)).re = (M 0 0).re / 4 + 3 * (M 1 1).re / 4 + Real.sqrt 3 / 2 * (M 1 0).re ∧
    (form M (trineVec 2)).re = (M 0 0).re / 4 + 3 * (M 1 1).re / 4 - Real.sqrt 3 / 2 * (M 1 0).re := by
  have h01 : M 0 1 = star (M 1 0) := by
    have := congrFun (congrFun hH 0) 1; rw [Matrix.conjTranspose_apply] at this; exact this.symm
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [form, trineVec, Fin.sum_univ_two]
  · simp [form, trineVec, Fin.sum_univ_two, h01, Complex.mul_re, -Complex.ofReal_div, Complex.conj_ofReal]
    linear_combination ((M 1 1).re / 4) * hs
  · simp [form, trineVec, Fin.sum_univ_two, h01, Complex.mul_re, -Complex.ofReal_div, Complex.conj_ofReal]
    linear_combination ((M 1 1).re / 4) * hs

theorem le_of_sq_le (T c : ℝ) (hc : 0 ≤ c) (h : T ^ 2 ≤ c ^ 2) : T ≤ c := by
  nlinarith [sq_nonneg (T - c), sq_nonneg (T + c)]

/-- For a positive matrix of trace one, the trine's vectors are read at most √3/2 apart. -/
theorem key_ineq (M : M2) (hH : Mᴴ = M) (hP : ∀ x, 0 ≤ (form M x).re) (htr : (M 0 0).re + (M 1 1).re = 1)
    (o o' : Fin 3) : (form M (trineVec o)).re - (form M (trineVec o')).re ≤ Real.sqrt 3 / 2 := by
  obtain ⟨f0, f1, f2⟩ := form_trine M hH
  obtain ⟨ha, hd, hn⟩ := WeakSplit.offdiag_sq_le M hH (fun v => hP v)
  set a := (M 0 0).re
  set d := (M 1 1).re
  set x := (M 1 0).re
  have hx : x ^ 2 ≤ a * d := by
    have h01 : M 0 1 = star (M 1 0) := by
      have := congrFun (congrFun hH 0) 1; rw [Matrix.conjTranspose_apply] at this; exact this.symm
    have : Complex.normSq (M 0 1) = (M 1 0).re ^ 2 + (M 1 0).im ^ 2 := by
      rw [h01, Complex.star_def, Complex.normSq_conj, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (M 1 0).im]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hu : (a - d) ^ 2 + 4 * x ^ 2 ≤ 1 := by nlinarith
  -- the six differences
  have d01 : a - (a / 4 + 3 * d / 4 + Real.sqrt 3 / 2 * x) ≤ Real.sqrt 3 / 2 := by
    apply le_of_sq_le _ _ hc
    nlinarith [sq_nonneg (3 / 4 * (2 * x) + Real.sqrt 3 / 4 * (a - d))]
  have d02 : a - (a / 4 + 3 * d / 4 - Real.sqrt 3 / 2 * x) ≤ Real.sqrt 3 / 2 := by
    apply le_of_sq_le _ _ hc
    nlinarith [sq_nonneg (3 / 4 * (2 * x) - Real.sqrt 3 / 4 * (a - d))]
  have d10 : (a / 4 + 3 * d / 4 + Real.sqrt 3 / 2 * x) - a ≤ Real.sqrt 3 / 2 := by
    apply le_of_sq_le _ _ hc
    nlinarith [sq_nonneg (3 / 4 * (2 * x) + Real.sqrt 3 / 4 * (a - d))]
  have d20 : (a / 4 + 3 * d / 4 - Real.sqrt 3 / 2 * x) - a ≤ Real.sqrt 3 / 2 := by
    apply le_of_sq_le _ _ hc
    nlinarith [sq_nonneg (3 / 4 * (2 * x) - Real.sqrt 3 / 4 * (a - d))]
  have hx2 : x ≤ 1 / 2 ∧ -x ≤ 1 / 2 := by
    constructor <;> nlinarith [sq_nonneg (a - d)]
  fin_cases o <;> fin_cases o' <;> simp only [f0, f1, f2, sub_self, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | exact hc | exact d01 | exact d02 | exact d10 | exact d20 | nlinarith [hx2.1, hx2.2]

theorem Py_ct (v : ℂ) : (Py v)ᴴ = Py v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Py, Matrix.conjTranspose_apply]

theorem Py_pos (v : ℂ) (hv : ‖v‖ = 1) (x : Fin 2 → ℂ) : 0 ≤ (form (Py v) x).re := by
  rw [APFOne.Core.form_Py_expand]
  set z := conj (x 0) * v * x 1
  have hz : ‖z‖ = ‖x 0‖ * ‖x 1‖ := by simp [z, hv]
  have hre : -‖z‖ ≤ z.re := by have := Complex.abs_re_le_norm z; linarith [neg_abs_le z.re]
  have n0 : ‖x 0‖ ^ 2 = (x 0).re * (x 0).re + (x 0).im * (x 0).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have n1 : ‖x 1‖ ^ 2 = (x 1).re * (x 1).re + (x 1).im * (x 1).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re]
  norm_num
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), hre, hz]

theorem form_im_herm (M : M2) (hH : Mᴴ = M) (x : Fin 2 → ℂ) : (form M x).im = 0 := by
  have h := APFOne.Core.star_form M x
  rw [hH] at h
  have := congrArg Complex.im h
  simp at this; linarith

theorem nsq_trine (o : Fin 3) : nsq (trineVec o) = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases o <;> simp [nsq, trineVec, Fin.sum_univ_two, Complex.normSq_apply, -Complex.ofReal_div] <;>
    nlinarith [hs]

theorem mix_form {ι : Type} [Fintype ι] (w : ι → ℝ) (Wu : ι → M2) (G : ι → M2) (V : M2) (y : Fin 2 → ℂ) :
    (form (Vᴴ * (∑ j, ((w j : ℝ) : ℂ) • ((Wu j)ᴴ * G j * Wu j)) * V) y).re =
      ∑ j, w j * (form ((Wu j * V)ᴴ * G j * (Wu j * V)) y).re := by
  have h1 : Vᴴ * (∑ j, ((w j : ℝ) : ℂ) • ((Wu j)ᴴ * G j * Wu j)) * V =
      ∑ j, ((w j : ℝ) : ℂ) • ((Wu j * V)ᴴ * G j * (Wu j * V)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, APFSib.Steering.form_finsum, Complex.re_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [form_smul, Complex.re_ofReal_mul])

/-- Mixtures of unitary turns of members are members. -/
theorem mix_mem {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (Wu : ι → M2) (hWu : ∀ j, (Wu j)ᴴ * Wu j = 1) (G : ι → Fin 3 → M2) (hG : ∀ j, G j ∈ simFam ()) :
    (fun o => ∑ j, ((w j : ℝ) : ℂ) • ((Wu j)ᴴ * G j o * Wu j)) ∈ simFam () := by
  refine ⟨fun o x => ?_, ?_, fun V hV => ?_⟩
  · have e : form (∑ j, ((w j : ℝ) : ℂ) • ((Wu j)ᴴ * G j o * Wu j)) x =
        ∑ j, ((w j : ℝ) : ℂ) * form (G j o) (Wu j *ᵥ x) := by
      rw [APFSib.Steering.form_finsum]
      exact Finset.sum_congr rfl (fun j _ => by rw [form_smul, form_conj])
    rw [e]
    have hp := fun j => (hG j).1 o (Wu j *ᵥ x)
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.im_sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [Complex.im_ofReal_mul, (hp j).1, mul_zero])
    · rw [Complex.re_sum]
      exact Finset.sum_nonneg (fun j _ => by rw [Complex.re_ofReal_mul]; exact mul_nonneg (hw j) (hp j).2.1)
    · rw [Complex.re_sum]
      calc ∑ j, (((w j : ℝ) : ℂ) * form (G j o) (Wu j *ᵥ x)).re ≤ ∑ j, w j * nsq x := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [Complex.re_ofReal_mul]
            have := (hp j).2.2
            rw [nsq_mulVec (Wu j) (hWu j)] at this
            exact mul_le_mul_of_nonneg_left this (hw j)
        _ = nsq x := by rw [← Finset.sum_mul, hs, one_mul]
  · rw [Finset.sum_comm]
    have : ∀ j, ∑ o, ((w j : ℝ) : ℂ) • ((Wu j)ᴴ * G j o * Wu j) = ((w j : ℝ) : ℂ) • (1 : M2) := fun j => by
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, (hG j).2.1, Matrix.mul_one, hWu j]
    simp only [this]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]
  · have e : ∀ o, (form (Vᴴ * (∑ j, ((w j : ℝ) : ℂ) • ((Wu j)ᴴ * G j o * Wu j)) * V) (trineVec o)).re =
        ∑ j, w j * (form ((Wu j * V)ᴴ * G j o * (Wu j * V)) (trineVec o)).re := fun o =>
      mix_form w Wu (fun j => G j o) V (trineVec o)
    unfold trineScore
    simp only [e]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ o, w j * (form ((Wu j * V)ᴴ * G j o * (Wu j * V)) (trineVec o)).re
        = ∑ j, w j * trineScore (fun o => (Wu j * V)ᴴ * G j o * (Wu j * V)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [trineScore, Finset.mul_sum]
      _ ≤ ∑ j, w j * (1 + Real.sqrt 3 / 2) := by
          refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
          exact (hG j).2.2 (Wu j * V) (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Wu j)ᴴ,
            hWu j, Matrix.one_mul, hV])
      _ = 1 + Real.sqrt 3 / 2 := by rw [← Finset.sum_mul, hs, one_mul]

theorem double_sum (c₁ c₂ α : Fin 3 → ℝ) (h₁0 : ∀ o, 0 ≤ c₁ o) (h₁1 : ∑ o, c₁ o = 1) (h₂0 : ∀ o, 0 ≤ c₂ o)
    (h₂1 : ∑ o, c₂ o = 1) (K : ℝ) (h : ∀ o o', α o - α o' ≤ K) :
    ∑ o, (c₁ o * α o + c₂ o * (1 - α o)) ≤ 1 + K := by
  have key : ∑ o, (c₁ o * α o + c₂ o * (1 - α o)) - (1 + K) =
      ∑ o, ∑ o', c₁ o * c₂ o' * (α o - α o' - K) := by
    have e1 : ∑ o, ∑ o', c₁ o * c₂ o' * (α o - α o' - K) =
        (∑ o, c₁ o * α o) * (∑ o', c₂ o') - (∑ o, c₁ o) * (∑ o', c₂ o' * α o') - K * (∑ o, c₁ o) * (∑ o', c₂ o') := by
      simp only [Fin.sum_univ_three]
      ring
    rw [e1, h₁1, h₂1, Finset.sum_add_distrib]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h₂1]
    ring
  have : ∑ o, ∑ o', c₁ o * c₂ o' * (α o - α o' - K) ≤ 0 :=
    Finset.sum_nonpos (fun o _ => Finset.sum_nonpos (fun o' _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h₁0 o) (h₂0 o')) (by linarith [h o o'])))
  linarith

/-- A reading's output with probability tuples on its two sides is a member. -/
theorem reading_mem (c₁ c₂ : Fin 3 → ℝ) (h₁0 : ∀ o, 0 ≤ c₁ o) (h₁1 : ∑ o, c₁ o = 1) (h₂0 : ∀ o, 0 ≤ c₂ o)
    (h₂1 : ∑ o, c₂ o = 1) (v : ℂ) (hv : ‖v‖ = 1) :
    (fun o => ((c₁ o : ℝ) : ℂ) • Py v + ((c₂ o : ℝ) : ℂ) • Py (-v)) ∈ simFam () := by
  have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
  have hle : ∀ (c : Fin 3 → ℝ), (∀ o, 0 ≤ c o) → ∑ o, c o = 1 → ∀ o, c o ≤ 1 := fun c h0 h1 o =>
    h1 ▸ Finset.single_le_sum (fun o _ => h0 o) (Finset.mem_univ o)
  refine ⟨fun o x => ?_, ?_, fun V hV => ?_⟩
  · rw [form_add, form_smul, form_smul]
    have i1 := form_im_herm (Py v) (Py_ct v) x
    have i2 := form_im_herm (Py (-v)) (Py_ct (-v)) x
    have p1 := Py_pos v hv x
    have p2 := Py_pos (-v) hv' x
    have hsum : (form (Py v) x).re + (form (Py (-v)) x).re = nsq x := by
      rw [← Complex.add_re, ← form_add, APFOne.Core.Py_add_neg, form_one]; simp
    refine ⟨?_, ?_, ?_⟩
    · simp [Complex.mul_im, i1, i2]
    · simp only [Complex.add_re, Complex.re_ofReal_mul]
      exact add_nonneg (mul_nonneg (h₁0 o) p1) (mul_nonneg (h₂0 o) p2)
    · simp only [Complex.add_re, Complex.re_ofReal_mul]
      nlinarith [hle c₁ h₁0 h₁1 o, hle c₂ h₂0 h₂1 o]
  · rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      h₁1, h₂1, Complex.ofReal_one, one_smul, one_smul, APFOne.Core.Py_add_neg]
  · set M := Vᴴ * Py v * V
    have hV' := unitary_comm V hV
    have hMH : Mᴴ = M := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Py_ct, Matrix.mul_assoc]
    have hMP : ∀ y, 0 ≤ (form M y).re := fun y => by
      simp only [M]; rw [form_conj]; exact Py_pos v hv _
    have hMt : (M 0 0).re + (M 1 1).re = 1 := by
      rw [← Complex.add_re]
      simp only [M]
      rw [WeakSplit.trace_conj (Py v) V hV']
      simp [Py]; norm_num
    have hneg : Vᴴ * Py (-v) * V = 1 - M := by
      rw [APFOne.Core.Py_neg_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV]
    have e : ∀ o, (form (Vᴴ * (((c₁ o : ℝ) : ℂ) • Py v + ((c₂ o : ℝ) : ℂ) • Py (-v)) * V) (trineVec o)).re =
        c₁ o * (form M (trineVec o)).re + c₂ o * (1 - (form M (trineVec o)).re) := fun o => by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hneg,
        form_add, form_smul, form_smul, form_sub, form_one, nsq_trine]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      rfl
    unfold trineScore
    simp only [e]
    exact double_sum c₁ c₂ (fun o => (form M (trineVec o)).re) h₁0 h₁1 h₂0 h₂1 _ (key_ineq M hMH hMP hMt)

theorem pcf_one : PCf (1 : M2) := fun x => by
  rw [form_one]; simp [nsq_nonneg x]

theorem pcf_zero : PCf (0 : M2) := fun x => by
  rw [APFSib.Steering.form_zero]; simp [nsq_nonneg x]

/-- The leaf tuples are members. -/
theorem leaf_in (a : Fin 3) : leafTup a ∈ simFam () := by
  refine ⟨fun o => ?_, ?_, fun V hV => ?_⟩
  · unfold leafTup; split_ifs
    · exact pcf_one
    · exact pcf_zero
  · simp [leafTup]
  · unfold trineScore leafTup
    have e : ∀ o, (form (Vᴴ * (if o = a then (1 : M2) else 0) * V) (trineVec o)).re = if o = a then 1 else 0 :=
      fun o => by
        split_ifs with h
        · rw [Matrix.mul_one, hV, form_one, nsq_trine]; simp
        · simp [APFSib.Steering.form_zero]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : 0 ≤ Real.sqrt 3 / 2 := by positivity
    linarith

/-- The three-four-five turn never comes back. -/
theorem z_free : ∀ m : ℕ, 0 < m → APFSib.ThreeFourFive.z ^ m ≠ 1 := by
  intro m hm h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  apply APFSib.ThreeFourFive.no_power_of_three_plus_four_i_is_a_power_of_five n
  have h5 : (5 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have : ((3 + 4 * Complex.I) / 5) ^ (n + 1) = 1 := h
  rw [div_pow, div_eq_one_iff_eq h5] at this
  exact this

/-- The family meets the tuple step laws, with the three-four-five turn, a reading along the second axis and a balanced
quarter turn. -/
theorem simFam_step_laws : Nonempty (TupStepLaws simFam) := by
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hrdef
  have hr : r * r = 1 / 2 := by
    rw [hrdef, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hrc : conj r = r := Complex.conj_ofReal _
  have hY := APFOne.Core.ymatR_unitary r 1 hr hrc (by simp)
  have hrn : Complex.normSq r = 1 / 2 := by
    rw [hrdef, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hD1 : D 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  refine ⟨⟨fun _ o => leaf_in o, fun _ G hG o => small_of_PCf (hG.1 o), fun _ => ?_, fun _ => ?_, 1, one_pos,
    fun _ => ?_⟩⟩
  · have hu : ∀ j : Fin 2, ‖(![APFSib.ThreeFourFive.z, 1] : Fin 2 → ℂ) j‖ = 1 := fun j => by
      fin_cases j <;> simp [APFSib.ThreeFourFive.norm_z]
    have hw : ∀ j : Fin 2, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
    have hws : ∑ j, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by simp [Fin.sum_univ_two]; norm_num
    exact ⟨2, ![1 / 2, 1 / 2], ![APFSib.ThreeFourFive.z, 1], hw, hws, hu, 0, (by norm_num), (by norm_num),
      (by simpa using z_free),
      fun G hG => mix_mem _ hw hws (fun j => D ((![APFSib.ThreeFourFive.z, 1] : Fin 2 → ℂ) j))
        (fun j => D_unitary _ (hu j)) G hG⟩
  · refine ⟨1, 2, ![1, 1], ![true, false], fun _ => ![1, 0], fun _ => (), by simp, fun j => by fin_cases j <;> norm_num,
      fun j => by simp [nsq, Fin.sum_univ_two], by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two],
      fun G hG => ?_⟩
    have hc : ∀ j : Fin 2, (∀ o, 0 ≤ (form (G j o) ![1, 0]).re) ∧ ∑ o, (form (G j o) ![1, 0]).re = 1 := fun j =>
      ⟨fun o => ((hG j).1 o ![1, 0]).2.1, by
        rw [← Complex.re_sum, ← APFSib.Steering.form_finsum, (hG j).2.1, form_one]; simp [nsq, Fin.sum_univ_two]⟩
    have := reading_mem (fun o => (form (G 0 o) ![1, 0]).re) (fun o => (form (G 1 o) ![1, 0]).re) (hc 0).1 (hc 0).2
      (hc 1).1 (hc 1).2 1 (by simp)
    convert this using 2 with o
    simp [Fin.sum_univ_two]
  · refine ⟨APFOne.Core.ymatR r 1, hY, by simp [hrn], by simp [hrn], 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => (),
      0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ => by norm_num, fun j => j.elim0, by simp,
      by simp, fun _ => by simp, fun _ => Or.inl rfl, fun j => j.elim0, fun GS GM hGS _ => ?_⟩
    have hWu : (D 1 * APFOne.Core.ymatR r 1 * D 1)ᴴ * (D 1 * APFOne.Core.ymatR r 1 * D 1) = 1 := by
      rw [hD1, Matrix.one_mul, Matrix.mul_one]; exact hY
    have := mix_mem (fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by simp) (fun _ => D 1 * APFOne.Core.ymatR r 1 * D 1)
      (fun _ => hWu) GS hGS
    convert this using 2 with o
    simp

theorem form_outer (ψ x : Fin 2 → ℂ) :
    form (Matrix.of (fun i j => ψ i * star (ψ j))) x =
      ((Complex.normSq (star (x 0) * ψ 0 + star (x 1) * ψ 1) : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp [form, Fin.sum_univ_two]
  ring

theorem trine_pcf (o : Fin 3) : PCf (trine o) := by
  intro x
  rw [trine, form_smul, form_outer, ← Complex.ofReal_mul]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re]; exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  rw [Complex.ofReal_re]
  have hcs := APFOne.Core.row_cs (star (x 0)) (star (x 1)) (trineVec o 0) (trineVec o 1)
  have hψ : ‖trineVec o 0‖ ^ 2 + ‖trineVec o 1‖ ^ 2 = 1 := by
    have := nsq_trine o
    simpa [nsq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq] using this
  have hx : nsq x = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by simp [nsq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_eq_norm_sq, hx]
  rw [norm_star, norm_star, hψ, mul_one] at hcs
  have h0 : 0 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by positivity
  nlinarith

theorem trine_sum : ∑ o, trine o = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsC : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by exact_mod_cast hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trine, trineVec, Fin.sum_univ_three, Matrix.sum_apply, -Complex.ofReal_div, Complex.conj_ofReal]
  · simp only [map_ofNat]; push_cast; ring
  · push_cast; linear_combination (1 / 3 : ℂ) * hsC

theorem trine_score : trineScore trine = 2 := by
  unfold trineScore
  have e : ∀ o, (form (trine o) (trineVec o)).re = 2 / 3 := fun o => by
    rw [trine, form_smul, form_outer, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hn := nsq_trine o
    have : star (trineVec o 0) * trineVec o 0 + star (trineVec o 1) * trineVec o 1 = ((nsq (trineVec o) : ℝ) : ℂ) := by
      simp only [nsq, Fin.sum_univ_two, Complex.ofReal_add, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    rw [this, hn, Complex.ofReal_one, Complex.normSq_one, mul_one]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The trine is not among the tuples the family comes near. -/
theorem trine_not_near : trine ∉ TupApproached simFam () := by
  intro h
  obtain ⟨G, hG, hGs⟩ := h (1 / 100) (by norm_num)
  have hb := hG.2.2 1 (by simp)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hb
  have hlow : ∀ o, (form (trine o) (trineVec o)).re - 1 / 100 ≤ (form (G o) (trineVec o)).re := fun o => by
    have := hGs o (trineVec o)
    rw [nsq_trine, mul_one, form_sub] at this
    have h2 := Complex.abs_re_le_norm (form (G o) (trineVec o) - form (trine o) (trineVec o))
    rw [Complex.sub_re] at h2
    have := abs_le.mp (h2.trans this)
    linarith [this.1]
  have hsum : trineScore trine - 3 / 100 ≤ trineScore G := by
    unfold trineScore
    simp only [Fin.sum_univ_three]
    linarith [hlow 0, hlow 1, hlow 2]
  rw [trine_score] at hsum
  have hs3 : Real.sqrt 3 < 1.9 := by
    have h0 := Real.sqrt_nonneg 3
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  linarith

/-- M5, the no-go: some family meets the tuple laws, with turns, readings and quarter turns, and misses the trine. -/
theorem tuple_laws_alone_miss_the_trine :
    ∃ B : Unit → Set (Fin 3 → M2), Nonempty (TupLaws B) ∧ trine ∉ B () := by
  obtain ⟨L⟩ := simFam_step_laws
  exact ⟨TupApproached simFam, tup_approached_laws L, trine_not_near⟩

end APFOne.NoGo
