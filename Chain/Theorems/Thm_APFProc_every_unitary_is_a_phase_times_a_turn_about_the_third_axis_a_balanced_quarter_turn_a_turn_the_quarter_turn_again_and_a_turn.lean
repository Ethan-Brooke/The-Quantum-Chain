/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 291, 2026-11-29; not gated, not reviewed)
name: APFProc_every_unitary_is_a_phase_times_a_turn_about_the_third_axis_a_balanced_quarter_turn_a_turn_the_quarter_turn_again_and_a_turn
title: Every unitary on a way's two sides is a phase times a turn about the third axis, a balanced quarter turn, a turn about the third axis, the quarter turn again and a turn about the third axis; so as an action on states every unitary is three turns about the third axis and the balanced quarter turn twice; and the same with any two balanced quarter turns in place of the one taken twice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 08:21 Pacific: "Proceed as advised", on this seat's advice of
 08:16 (option (a)); this seat's RULING of 08:27 on processes read under the apparatus condition, piece 1 ("the 2x2
 algebra"). Sib's Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
 (M2, D); Mathlib's Matrix.conjTranspose, Complex.normSq and Real.sqrt. The construction is the one checked
 numerically in this seat's NOTE of 08:12 on the unitary closure (2,000 cases, worst residual 5e-12).
status: Theorems about 2 by 2 complex matrices. Nothing is derived from the inputs and nothing is said of the one
 world, its words or its processes.
statement: in words. Here a unitary is a 2 by 2 complex matrix A with Aᴴ A = 1, a turn about the third axis is
 D b = diag(1, b) with |b| = 1, and a balanced quarter turn is a unitary Q whose first row has |Q00|² = |Q01|² = 1/2.
 1. (entry_mul, col_facts, row_facts) The entries of a product; the columns of a unitary have length one and are
    orthogonal, and so is its first row.
 2. (D_unitary, unitary_mul, smul_unitary) A turn about the third axis is unitary; products of unitaries and a phase
    times a unitary are unitary.
 3. (entries_DVD) The four entries of l (D b1 V D b3).
 4. (align) Two unitaries A and V whose first entries have one length differ by a phase and two turns about the
    third axis: A = l (D b1 V D b3) with |l| = |b1| = |b3| = 1. The cases where V's first entry is nought, or its
    first column is the first axis, are taken apart.
 5. (entry_QDQ, middle) With a balanced quarter turn Q, the first entry of Q (D b) Q is Q00² + Q01 b Q10, and for
    every t from nought to one some b of length one makes its squared length t.
 6. (every_unitary_is_a_phase_times_turns_about_the_third_axis_and_a_balanced_quarter_turn_twice) For every
    balanced quarter turn Q and every unitary A there are l, b1, b2, b3 of length one with
    A = l (D b1 Q D b2 Q D b3).
 7. (every_unitary_action_is_turns_about_the_third_axis_and_a_balanced_quarter_turn_twice) So for every state ρ,
    A ρ Aᴴ = P ρ Pᴴ with P = D b1 Q D b2 Q D b3: the phase drops out.
 8. (entry_ADQ, entry_mul_D, D_mul_star) The first entry of A (D b) Qᴴ; a turn about the third axis taken first
    keeps the first entry; D b D (conjugate of b) = 1 for b of length one.
 9. (half) For every unitary A and balanced quarter turn Q, some b of length one makes the first entry of A (D b) Qᴴ
    of squared length one half, and so does -b.
 10. (every_unitary_is_a_phase_times_turns_about_the_third_axis_and_any_two_balanced_quarter_turns) For any two
    balanced quarter turns Q1 and Q2 (each unitary; Q1's first entry and Q2's first row of squared length one half)
    and every unitary A, there are l, b1, b2, b3 of length one with A = l (D b1 Q1 D b2 Q2 D b3).
 11. (flip_entry, half_of_zero) For a balanced quarter turn Q, Q D(-1) Qᴴ has first entry nought; and for a unitary
    A whose first entry is nought, A (D b) Qᴴ has first entry of squared length one half for every b of length one.
note: This is the algebra of piece 1 of the RULING of 08:27; it needs turns about the third axis by every angle. The
 channel side of piece 1, from the laws of a turn that never comes back and a balanced quarter turn with retries, is
 the theorem file of the same pass, which uses align and half. Not typed here: channels, the apparatus condition, the
 bridge's processes, or KProcessUnitary. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Matrix APFSib.Steering

namespace APFProc.Euler

theorem entry_mul (A B : M2) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

theorem col_facts (W : M2) (h : Wᴴ * W = 1) :
    Complex.normSq (W 0 0) + Complex.normSq (W 1 0) = 1 ∧
    Complex.normSq (W 0 1) + Complex.normSq (W 1 1) = 1 ∧
    star (W 0 0) * W 0 1 + star (W 1 0) * W 1 1 = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [entry_mul, conjTranspose_apply, Matrix.one_apply_eq] at h00 h11
  simp only [entry_mul, conjTranspose_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  rw [star_mul_self, star_mul_self] at h00 h11
  refine ⟨?_, ?_, h01⟩
  · exact_mod_cast h00
  · exact_mod_cast h11

theorem row_facts (W : M2) (h : Wᴴ * W = 1) :
    Complex.normSq (W 0 0) + Complex.normSq (W 0 1) = 1 := by
  have h' : W * Wᴴ = 1 := mul_eq_one_comm.mp h
  have h00 := congrFun (congrFun h' 0) 0
  simp only [entry_mul, conjTranspose_apply, Matrix.one_apply_eq] at h00
  rw [mul_comm (W 0 0), mul_comm (W 0 1), star_mul_self, star_mul_self] at h00
  exact_mod_cast h00

theorem D_unitary (b : ℂ) (hb : Complex.normSq b = 1) : (D b)ᴴ * D b = 1 := by
  ext i j
  have hc : (starRingEnd ℂ) b * b = 1 := by rw [← Complex.normSq_eq_conj_mul_self, hb]; simp
  fin_cases i <;> fin_cases j <;> simp [D, entry_mul, conjTranspose_apply, hc]

theorem unitary_mul (A B : M2) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul]
  calc Bᴴ * Aᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hB]

theorem smul_unitary (l : ℂ) (hl : Complex.normSq l = 1) (A : M2) (hA : Aᴴ * A = 1) :
    (l • A)ᴴ * (l • A) = 1 := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, star_mul_self, hl]
  simp

theorem entries_DVD (l b1 b3 : ℂ) (V : M2) :
    (l • (D b1 * V * D b3)) 0 0 = l * V 0 0 ∧ (l • (D b1 * V * D b3)) 0 1 = l * (V 0 1 * b3) ∧
    (l • (D b1 * V * D b3)) 1 0 = l * (b1 * V 1 0) ∧ (l • (D b1 * V * D b3)) 1 1 = l * (b1 * V 1 1 * b3) := by
  simp only [Matrix.smul_apply, entry_mul, smul_eq_mul]
  simp [D]

/-- Two unitaries whose first entries have one length differ by a phase and two turns about the third axis. -/
theorem align (A V : M2) (hA : Aᴴ * A = 1) (hV : Vᴴ * V = 1)
    (h : Complex.normSq (A 0 0) = Complex.normSq (V 0 0)) :
    ∃ l b1 b3 : ℂ, Complex.normSq l = 1 ∧ Complex.normSq b1 = 1 ∧ Complex.normSq b3 = 1 ∧
      A = l • (D b1 * V * D b3) := by
  obtain ⟨a1, a2, a3⟩ := col_facts A hA
  obtain ⟨v1, v2, v3⟩ := col_facts V hV
  have ar := row_facts A hA
  have vr := row_facts V hV
  by_cases h00 : V 0 0 = 0
  · -- the first entries are nought
    have hA00 : A 0 0 = 0 := by
      rw [← Complex.normSq_eq_zero, h, h00, map_zero]
    have nv10 : Complex.normSq (V 1 0) = 1 := by rw [h00, map_zero] at v1; linarith
    have na10 : Complex.normSq (A 1 0) = 1 := by rw [hA00, map_zero] at a1; linarith
    have nv01 : Complex.normSq (V 0 1) = 1 := by rw [h00, map_zero] at vr; linarith
    have na01 : Complex.normSq (A 0 1) = 1 := by rw [hA00, map_zero] at ar; linarith
    have hv10 : V 1 0 ≠ 0 := by intro e; rw [e, map_zero] at nv10; norm_num at nv10
    have hv01 : V 0 1 ≠ 0 := by intro e; rw [e, map_zero] at nv01; norm_num at nv01
    have hsv10 : star (V 1 0) ≠ 0 := star_ne_zero.mpr hv10
    have hsa10 : star (A 1 0) ≠ 0 := by
      intro e; rw [star_eq_zero] at e; rw [e, map_zero] at na10; norm_num at na10
    have hv11 : V 1 1 = 0 := by
      rw [h00, star_zero, zero_mul, zero_add] at v3
      exact (mul_eq_zero.mp v3).resolve_left hsv10
    have ha11 : A 1 1 = 0 := by
      rw [hA00, star_zero, zero_mul, zero_add] at a3
      exact (mul_eq_zero.mp a3).resolve_left hsa10
    refine ⟨1, A 1 0 / V 1 0, A 0 1 / V 0 1, by simp, ?_, ?_, ?_⟩
    · rw [Complex.normSq_div, na10, nv10]; norm_num
    · rw [Complex.normSq_div, na01, nv01]; norm_num
    · obtain ⟨e1, e2, e3, e4⟩ := entries_DVD 1 (A 1 0 / V 1 0) (A 0 1 / V 0 1) V
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue] at e1 ⊢; rw [e1, h00, hA00]; ring
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at e2 ⊢; rw [e2]; field_simp
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at e3 ⊢; rw [e3]; field_simp
      · simp only [Fin.isValue, Fin.mk_one] at e4 ⊢; rw [e4, hv11, ha11]; ring
  · by_cases h10 : V 1 0 = 0
    · -- the first column is the first axis
      have nv00 : Complex.normSq (V 0 0) = 1 := by rw [h10, map_zero] at v1; linarith
      have na00 : Complex.normSq (A 0 0) = 1 := by rw [h]; exact nv00
      have hA10 : A 1 0 = 0 := by
        rw [← Complex.normSq_eq_zero]; linarith
      have nv01 : Complex.normSq (V 0 1) = 0 := by linarith
      have na01 : Complex.normSq (A 0 1) = 0 := by linarith
      have hv01 : V 0 1 = 0 := Complex.normSq_eq_zero.mp nv01
      have ha01 : A 0 1 = 0 := Complex.normSq_eq_zero.mp na01
      have nv11 : Complex.normSq (V 1 1) = 1 := by rw [hv01, map_zero] at v2; linarith
      have na11 : Complex.normSq (A 1 1) = 1 := by rw [ha01, map_zero] at a2; linarith
      have hv11 : V 1 1 ≠ 0 := by intro e; rw [e, map_zero] at nv11; norm_num at nv11
      have hA00 : A 0 0 ≠ 0 := by intro e; rw [e, map_zero] at na00; norm_num at na00
      set l := A 0 0 / V 0 0 with hl
      have hl0 : l ≠ 0 := div_ne_zero hA00 h00
      have nl : Complex.normSq l = 1 := by rw [hl, Complex.normSq_div, na00, nv00]; norm_num
      refine ⟨l, 1, A 1 1 / (l * V 1 1), nl, by simp, ?_, ?_⟩
      · rw [Complex.normSq_div, Complex.normSq_mul, na11, nl, nv11]; norm_num
      · obtain ⟨e1, e2, e3, e4⟩ := entries_DVD l 1 (A 1 1 / (l * V 1 1)) V
        ext i j
        fin_cases i <;> fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue] at e1 ⊢; rw [e1, hl]; field_simp
        · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at e2 ⊢; rw [e2, hv01, ha01]; ring
        · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at e3 ⊢; rw [e3, h10, hA10]; ring
        · simp only [Fin.isValue, Fin.mk_one] at e4 ⊢; rw [e4]; field_simp
    · -- the general case
      have hA00 : A 0 0 ≠ 0 := by
        intro e; apply h00; rw [← Complex.normSq_eq_zero, ← h, e, map_zero]
      have nA10 : Complex.normSq (A 1 0) = Complex.normSq (V 1 0) := by linarith
      have hA10 : A 1 0 ≠ 0 := by
        intro e; apply h10; rw [← Complex.normSq_eq_zero, ← nA10, e, map_zero]
      have nV01 : Complex.normSq (V 0 1) = Complex.normSq (V 1 0) := by linarith
      have nA01 : Complex.normSq (A 0 1) = Complex.normSq (V 1 0) := by linarith
      have hV01 : V 0 1 ≠ 0 := by
        intro e; apply h10; rw [← Complex.normSq_eq_zero, ← nV01, e, map_zero]
      have pV10 : Complex.normSq (V 1 0) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
      set l := A 0 0 / V 0 0 with hl
      have hl0 : l ≠ 0 := div_ne_zero hA00 h00
      have nl : Complex.normSq l = 1 := by
        rw [hl, Complex.normSq_div, h, div_self]; rwa [Ne, Complex.normSq_eq_zero]
      set b1 := A 1 0 / (l * V 1 0) with hb1
      set b3 := A 0 1 / (l * V 0 1) with hb3
      have nb1 : Complex.normSq b1 = 1 := by
        rw [hb1, Complex.normSq_div, Complex.normSq_mul, nl, nA10, one_mul, div_self pV10]
      have nb3 : Complex.normSq b3 = 1 := by
        rw [hb3, Complex.normSq_div, Complex.normSq_mul, nl, nA01, nV01, one_mul, div_self pV10]
      refine ⟨l, b1, b3, nl, nb1, nb3, ?_⟩
      set W := l • (D b1 * V * D b3) with hW
      have hWu : Wᴴ * W = 1 :=
        smul_unitary l nl _ (unitary_mul _ _ (unitary_mul _ _ (D_unitary b1 nb1) hV) (D_unitary b3 nb3))
      obtain ⟨-, -, w3⟩ := col_facts W hWu
      obtain ⟨e1, e2, e3, -⟩ := entries_DVD l b1 b3 V
      have f00 : W 0 0 = A 0 0 := by rw [hW, e1, hl]; field_simp
      have f01 : W 0 1 = A 0 1 := by rw [hW, e2, hb3]; field_simp
      have f10 : W 1 0 = A 1 0 := by rw [hW, e3, hb1]; field_simp
      have f11 : W 1 1 = A 1 1 := by
        rw [f00, f01, f10] at w3
        have hs : star (A 1 0) ≠ 0 := star_ne_zero.mpr hA10
        have : star (A 1 0) * (W 1 1 - A 1 1) = 0 := by linear_combination w3 - a3
        have := (mul_eq_zero.mp this).resolve_left hs
        linear_combination this
      ext i j
      fin_cases i <;> fin_cases j
      · exact f00.symm
      · exact f01.symm
      · exact f10.symm
      · exact f11.symm

theorem entry_QDQ (Q : M2) (b : ℂ) : (Q * D b * Q) 0 0 = Q 0 0 * Q 0 0 + Q 0 1 * b * Q 1 0 := by
  simp only [entry_mul]
  simp [D]

/-- With a balanced quarter turn, the first entry of the quarter turn, a turn about the third axis and the quarter
turn again takes every length from nought to one. -/
theorem middle (Q : M2) (hQ : Qᴴ * Q = 1) (h0 : Complex.normSq (Q 0 0) = 1 / 2)
    (h1 : Complex.normSq (Q 0 1) = 1 / 2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ b : ℂ, Complex.normSq b = 1 ∧ Complex.normSq ((Q * D b * Q) 0 0) = t := by
  obtain ⟨c1, -, -⟩ := col_facts Q hQ
  have h10 : Complex.normSq (Q 1 0) = 1 / 2 := by linarith
  set A := Q 0 0 * Q 0 0 with hA
  set B := Q 0 1 * Q 1 0 with hB
  have nA : Complex.normSq A = 1 / 4 := by rw [hA, Complex.normSq_mul, h0]; norm_num
  have nB : Complex.normSq B = 1 / 4 := by rw [hB, Complex.normSq_mul, h1, h10]; norm_num
  have hB0 : B ≠ 0 := by intro e; rw [e, map_zero] at nB; norm_num at nB
  have htt : 0 ≤ t - t ^ 2 := by nlinarith
  set s := Real.sqrt (t - t ^ 2) with hs
  have hs2 : s ^ 2 = t - t ^ 2 := Real.sq_sqrt htt
  set e : ℂ := ⟨2 * t - 1, 2 * s⟩ with he
  have nE : Complex.normSq e = 1 := by
    rw [he, Complex.normSq_mk]; nlinarith
  have n1e : Complex.normSq (1 + e) = 4 * t := by
    have : (1 + e) = (⟨2 * t, 2 * s⟩ : ℂ) := by
      apply Complex.ext <;> simp [he]
    rw [this, Complex.normSq_mk]; nlinarith
  refine ⟨A / B * e, ?_, ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_div, nA, nB, nE]; norm_num
  · rw [entry_QDQ]
    have : Q 0 0 * Q 0 0 + Q 0 1 * (A / B * e) * Q 1 0 = A * (1 + e) := by
      have : Q 0 1 * (A / B * e) * Q 1 0 = A * e * (B / B) := by rw [hB]; ring
      rw [this, div_self hB0, ← hA]; ring
    rw [this, Complex.normSq_mul, nA, n1e]; ring

/-- Every unitary is a phase times a turn about the third axis, a balanced quarter turn, a turn about the third axis,
the quarter turn again, and a turn about the third axis. -/
theorem every_unitary_is_a_phase_times_turns_about_the_third_axis_and_a_balanced_quarter_turn_twice
    (Q A : M2) (hQ : Qᴴ * Q = 1) (h0 : Complex.normSq (Q 0 0) = 1 / 2) (h1 : Complex.normSq (Q 0 1) = 1 / 2)
    (hA : Aᴴ * A = 1) :
    ∃ l b1 b2 b3 : ℂ, Complex.normSq l = 1 ∧ Complex.normSq b1 = 1 ∧ Complex.normSq b2 = 1 ∧
      Complex.normSq b3 = 1 ∧ A = l • (D b1 * Q * D b2 * Q * D b3) := by
  obtain ⟨a1, -, -⟩ := col_facts A hA
  have t0 : 0 ≤ Complex.normSq (A 0 0) := Complex.normSq_nonneg _
  have t1 : Complex.normSq (A 0 0) ≤ 1 := by linarith [Complex.normSq_nonneg (A 1 0)]
  obtain ⟨b2, nb2, hb2⟩ := middle Q hQ h0 h1 _ t0 t1
  have hV : (Q * D b2 * Q)ᴴ * (Q * D b2 * Q) = 1 :=
    unitary_mul _ _ (unitary_mul _ _ hQ (D_unitary b2 nb2)) hQ
  obtain ⟨l, b1, b3, nl, nb1, nb3, e⟩ := align A (Q * D b2 * Q) hA hV hb2.symm
  refine ⟨l, b1, b2, b3, nl, nb1, nb2, nb3, ?_⟩
  rw [e]; simp only [Matrix.mul_assoc]

/-- So every unitary's action on a state is that of turns about the third axis and the balanced quarter turn twice:
the phase drops out. -/
theorem every_unitary_action_is_turns_about_the_third_axis_and_a_balanced_quarter_turn_twice
    (Q A : M2) (hQ : Qᴴ * Q = 1) (h0 : Complex.normSq (Q 0 0) = 1 / 2) (h1 : Complex.normSq (Q 0 1) = 1 / 2)
    (hA : Aᴴ * A = 1) :
    ∃ b1 b2 b3 : ℂ, Complex.normSq b1 = 1 ∧ Complex.normSq b2 = 1 ∧ Complex.normSq b3 = 1 ∧
      ∀ ρ : M2, A * ρ * Aᴴ = (D b1 * Q * D b2 * Q * D b3) * ρ * (D b1 * Q * D b2 * Q * D b3)ᴴ := by
  obtain ⟨l, b1, b2, b3, nl, nb1, nb2, nb3, e⟩ :=
    every_unitary_is_a_phase_times_turns_about_the_third_axis_and_a_balanced_quarter_turn_twice Q A hQ h0 h1 hA
  refine ⟨b1, b2, b3, nb1, nb2, nb3, fun ρ => ?_⟩
  have hl : l * star l = 1 := by
    rw [mul_comm, star_mul_self, nl]; simp
  rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hl, one_smul]

theorem entry_ADQ (A Q : M2) (b : ℂ) :
    (A * D b * Qᴴ) 0 0 = A 0 0 * star (Q 0 0) + A 0 1 * b * star (Q 0 1) := by
  simp only [entry_mul]
  simp [D, conjTranspose_apply]

theorem entry_mul_D (M : M2) (c : ℂ) : (M * D c) 0 0 = M 0 0 := by
  simp only [entry_mul]
  simp [D]

theorem D_mul_star (b : ℂ) (hb : Complex.normSq b = 1) : D b * D (star b) = 1 := by
  have hc : b * (starRingEnd ℂ) b = 1 := by rw [Complex.mul_conj, hb]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, entry_mul, hc]

/-- For every unitary A and balanced quarter turn Q, one turn about the third axis b makes the first entry of
A (D b) Qᴴ of squared length one half; and the same b turned by -1 does too. -/
theorem half (A Q : M2) (hA : Aᴴ * A = 1) (h0 : Complex.normSq (Q 0 0) = 1 / 2)
    (h1 : Complex.normSq (Q 0 1) = 1 / 2) :
    ∃ b : ℂ, Complex.normSq b = 1 ∧ Complex.normSq ((A * D b * Qᴴ) 0 0) = 1 / 2 ∧
      Complex.normSq ((A * D (-b) * Qᴴ) 0 0) = 1 / 2 := by
  have ar := row_facts A hA
  set x := A 0 0 * star (Q 0 0) with hx
  set y := A 0 1 * star (Q 0 1) with hy
  have nx : Complex.normSq x = Complex.normSq (A 0 0) / 2 := by
    rw [hx, Complex.normSq_mul]
    have : Complex.normSq (star (Q 0 0)) = 1 / 2 := by rw [← h0]; exact Complex.normSq_conj _
    rw [this]; ring
  have ny : Complex.normSq y = Complex.normSq (A 0 1) / 2 := by
    rw [hy, Complex.normSq_mul]
    have : Complex.normSq (star (Q 0 1)) = 1 / 2 := by rw [← h1]; exact Complex.normSq_conj _
    rw [this]; ring
  set z := x * (starRingEnd ℂ) y with hz
  have key : ∀ b : ℂ, Complex.normSq b = 1 → (z * (starRingEnd ℂ) b).re = 0 →
      Complex.normSq (x + y * b) = 1 / 2 := by
    intro b nb hre
    rw [Complex.normSq_add, nx, Complex.normSq_mul y b, nb, mul_one, ny, map_mul, ← mul_assoc, ← hz, hre]
    linarith
  have hentry : ∀ b : ℂ, (A * D b * Qᴴ) 0 0 = x + y * b := by
    intro b; rw [entry_ADQ, hx, hy]; ring
  have both : ∀ b : ℂ, Complex.normSq b = 1 → (z * (starRingEnd ℂ) b).re = 0 →
      Complex.normSq b = 1 ∧ Complex.normSq ((A * D b * Qᴴ) 0 0) = 1 / 2 ∧
        Complex.normSq ((A * D (-b) * Qᴴ) 0 0) = 1 / 2 := by
    intro b nb hre
    refine ⟨nb, ?_, ?_⟩
    · rw [hentry]; exact key b nb hre
    · rw [hentry]
      apply key (-b) (by rw [Complex.normSq_neg]; exact nb)
      rw [map_neg, mul_neg, Complex.neg_re, hre, neg_zero]
  by_cases hz0 : z = 0
  · exact ⟨1, both 1 (by simp) (by rw [hz0]; simp)⟩
  · set r : ℝ := ‖z‖ with hr
    have hrpos : 0 < r := norm_pos_iff.mpr hz0
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have nb : Complex.normSq (-Complex.I * z / (r : ℂ)) = 1 := by
      rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq z, ← hr]
      field_simp
    refine ⟨-Complex.I * z / (r : ℂ), both _ nb ?_⟩
    have : z * (starRingEnd ℂ) (-Complex.I * z / (r : ℂ)) = Complex.I * ((Complex.normSq z / r : ℝ) : ℂ) := by
      rw [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      rw [← Complex.mul_conj]
      ring
    rw [this]
    simp [Complex.mul_re]

/-- Every unitary is a phase times a turn about the third axis, one balanced quarter turn, a turn about the third
axis, another balanced quarter turn, and a turn about the third axis: the two quarter turns need not be the same. -/
theorem every_unitary_is_a_phase_times_turns_about_the_third_axis_and_any_two_balanced_quarter_turns
    (Q1 Q2 A : M2) (hQ1 : Q1ᴴ * Q1 = 1) (h10 : Complex.normSq (Q1 0 0) = 1 / 2)
    (hQ2 : Q2ᴴ * Q2 = 1) (h20 : Complex.normSq (Q2 0 0) = 1 / 2) (h21 : Complex.normSq (Q2 0 1) = 1 / 2)
    (hA : Aᴴ * A = 1) :
    ∃ l b1 b2 b3 : ℂ, Complex.normSq l = 1 ∧ Complex.normSq b1 = 1 ∧ Complex.normSq b2 = 1 ∧
      Complex.normSq b3 = 1 ∧ A = l • (D b1 * Q1 * D b2 * Q2 * D b3) := by
  obtain ⟨b, nb, hb, -⟩ := half A Q2 hA h20 h21
  have hQ2' : Q2 * Q2ᴴ = 1 := mul_eq_one_comm.mp hQ2
  have hQ2c : (Q2ᴴ)ᴴ * Q2ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hQ2'
  have hV : (A * D b * Q2ᴴ)ᴴ * (A * D b * Q2ᴴ) = 1 :=
    unitary_mul _ _ (unitary_mul _ _ hA (D_unitary b nb)) hQ2c
  obtain ⟨l, b1, b2, nl, nb1, nb2, e⟩ := align (A * D b * Q2ᴴ) Q1 hV hQ1 (by rw [hb, h10])
  have nbs : Complex.normSq (star b) = 1 := by rw [← nb]; exact Complex.normSq_conj b
  refine ⟨l, b1, b2, star b, nl, nb1, nb2, nbs, ?_⟩
  have hA' : A = (A * D b * Q2ᴴ) * Q2 * D (star b) := by
    calc A = A * (D b * D (star b)) := by rw [D_mul_star b nb, Matrix.mul_one]
      _ = A * D b * (Q2ᴴ * Q2) * D (star b) := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (A * D b * Q2ᴴ) * Q2 * D (star b) := by simp only [Matrix.mul_assoc]
  rw [hA', e, Matrix.smul_mul, Matrix.smul_mul]

/-- For a balanced quarter turn Q, Q turned by -1 about the third axis and Q undone has first entry nought. -/
theorem flip_entry (Q : M2) (h0 : Complex.normSq (Q 0 0) = 1 / 2) (h1 : Complex.normSq (Q 0 1) = 1 / 2) :
    (Q * D (-1) * Qᴴ) 0 0 = 0 := by
  rw [entry_ADQ]
  have e0 : Q 0 0 * star (Q 0 0) = ((Complex.normSq (Q 0 0) : ℝ) : ℂ) := Complex.mul_conj _
  have e1 : Q 0 1 * star (Q 0 1) = ((Complex.normSq (Q 0 1) : ℝ) : ℂ) := Complex.mul_conj _
  rw [h0] at e0; rw [h1] at e1
  linear_combination e0 - e1

/-- The first entry of A (D b) Qᴴ, for A whose first entry is nought, has squared length one half for every b of
length one and every balanced quarter turn Q. -/
theorem half_of_zero (A Q : M2) (hA : Aᴴ * A = 1) (hA0 : A 0 0 = 0) (h1 : Complex.normSq (Q 0 1) = 1 / 2)
    (b : ℂ) (hb : Complex.normSq b = 1) : Complex.normSq ((A * D b * Qᴴ) 0 0) = 1 / 2 := by
  have ar := row_facts A hA
  rw [hA0, map_zero, zero_add] at ar
  rw [entry_ADQ, hA0, zero_mul, zero_add, Complex.normSq_mul, Complex.normSq_mul, ar, hb,
    show Complex.normSq (star (Q 0 1)) = Complex.normSq (Q 0 1) from Complex.normSq_conj _, h1]
  ring

end APFProc.Euler
