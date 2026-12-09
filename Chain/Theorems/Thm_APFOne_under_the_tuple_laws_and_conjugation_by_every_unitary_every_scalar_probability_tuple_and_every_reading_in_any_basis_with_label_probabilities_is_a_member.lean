/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 301, 2026-11-29; not gated, not reviewed)
name: APFOne_under_the_tuple_laws_and_conjugation_by_every_unitary_every_scalar_probability_tuple_and_every_reading_in_any_basis_with_label_probabilities_is_a_member
title: Under the tuple laws and conjugation by every unitary, every scalar probability tuple, and every reading in
 any basis with label probabilities, is a member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". Sib's M1 Def, the tuple laws (draft b9594b98, her MSG_252 of 19:25), carried here byte for byte. This
 seat's MSG_254 (20:03), items 1 to 5, and its NOTE of 19:58, section 3. Rows 161 and 162. This pass's Def.
status: Theorems over Sib's tuple laws and this pass's Def. The conjugation by every unitary is a hypothesis, for
 Sib's M2 to supply. Nothing is derived from the inputs.
statement: in words.
 Throughout, B is a family of sets of k-tuples meeting Sib's step laws, and every member's conjugate by every
 unitary is a member (hconj).
 1. (nsq_eq, Py_add_neg, xm_unitary, xm_col, xm_back, exists_unitary_to) Any unit vector goes to any other by a
    unitary; the reading's two halves sum to one.
 2. (zvec_props) zv v t is a unit vector, and Py v reads it with chance t.
 3. (ymatR_unitary, ymatR_Py, ymatR_Py_neg) ymatR r v is a unitary taking the reading's halves to the two
    coordinate halves.
 4. (conj_unit, form_scal, sum_split, read_scal) A reading whose children are scalar tuples c₁ and c₂ gives
    c₁ o Py v + c₂ o Py (−v), at every situation, for some unit v.
 5. (Py_neg_eq, scal_mix) If scal c₁ and scal c₂ are members everywhere, so is scal (t c₁ + (1 − t) c₂), for every
    t in [0, 1]: a reading whose children are turned readings.
 6. (scal_simplex) So scal c is a member everywhere for every probability vector c; the leaf tuples are its corners.
 7. (leaf_mem) For every unitary Q and probability vectors g₀, g₁, the tuple o ↦ Q diag(g₀ o, g₁ o) Qᴴ is a member
    everywhere: a reading in Q's basis, then label probabilities.
note: M3's leaves need no mixture law: the reading law and conjugation give every label probability exactly. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheScalarTupleOfAListOfNumbersAVectorReadAlongVWithAGivenChanceTheReadingsTwoHalvesAsOneUnitaryAndTheInverseOfTheWeakMap
import Theorems.Thm_APFSib_the_steering_limit_from_a_turn_that_never_comes_back_a_reading_along_the_second_axis_and_a_balanced_quarter_turn_every_positive_contraction_is_approached

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple
open scoped ComplexConjugate

namespace APFOne.Core


theorem nsq_eq (x : Fin 2 → ℂ) (h : nsq x = 1) : conj (x 0) * x 0 + conj (x 1) * x 1 = 1 := by
  have e : ∀ c : ℂ, conj c * c = ((Complex.normSq c : ℝ) : ℂ) := fun c => by
    rw [Complex.normSq_eq_conj_mul_self]
  rw [e, e, ← Complex.ofReal_add]
  have : Complex.normSq (x 0) + Complex.normSq (x 1) = 1 := by
    simpa [nsq, Fin.sum_univ_two] using h
  rw [this, Complex.ofReal_one]

theorem Py_add_neg (v : ℂ) : Py v + Py (-v) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Py] <;> ring

/-- The unitary with first column `x`. -/
theorem xm_unitary (x : Fin 2 → ℂ) (h : nsq x = 1) :
    (!![x 0, -star (x 1); x 1, star (x 0)])ᴴ * !![x 0, -star (x 1); x 1, star (x 0)] = 1 := by
  have h' := nsq_eq x h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    first | linear_combination h' | ring

theorem xm_col (x : Fin 2 → ℂ) : !![x 0, -star (x 1); x 1, star (x 0)] *ᵥ ![1, 0] = x := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem xm_back (x : Fin 2 → ℂ) (h : nsq x = 1) :
    (!![x 0, -star (x 1); x 1, star (x 0)])ᴴ *ᵥ x = ![1, 0] := by
  have h' := nsq_eq x h
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination h'
  · ring

/-- Any unit vector goes to any other by a unitary. -/
theorem exists_unitary_to (x z : Fin 2 → ℂ) (hx : nsq x = 1) (hz : nsq z = 1) :
    ∃ Wt : M2, Wtᴴ * Wt = 1 ∧ Wt *ᵥ x = z := by
  set X : M2 := !![x 0, -star (x 1); x 1, star (x 0)]
  set Z : M2 := !![z 0, -star (z 1); z 1, star (z 0)]
  have hX : Xᴴ * X = 1 := xm_unitary x hx
  have hZ : Zᴴ * Z = 1 := xm_unitary z hz
  have hX' : X * Xᴴ = 1 := unitary_comm X hX
  refine ⟨Z * Xᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul, hX']
  · rw [← Matrix.mulVec_mulVec, xm_back x hx, xm_col z]

theorem zvec_props (v : ℂ) (hv : ‖v‖ = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    nsq ![v * (((Real.sqrt t - Real.sqrt (1 - t)) / Real.sqrt 2 : ℝ) : ℂ),
        (((Real.sqrt t + Real.sqrt (1 - t)) / Real.sqrt 2 : ℝ) : ℂ)] = 1 ∧
    form (Py v) ![v * (((Real.sqrt t - Real.sqrt (1 - t)) / Real.sqrt 2 : ℝ) : ℂ),
        (((Real.sqrt t + Real.sqrt (1 - t)) / Real.sqrt 2 : ℝ) : ℂ)] = (t : ℂ) := by
  set a : ℝ := (Real.sqrt t - Real.sqrt (1 - t)) / Real.sqrt 2
  set b : ℝ := (Real.sqrt t + Real.sqrt (1 - t)) / Real.sqrt 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hta : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have htb : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b, div_pow]
    field_simp
    nlinarith [hta, htb, h2]
  have hab2 : (a + b) ^ 2 = 2 * t := by
    have : a + b = 2 * Real.sqrt t / Real.sqrt 2 := by simp only [a, b]; ring
    rw [this, div_pow, mul_pow, hta, h2]; ring
  have hvv : conj v * v = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hv]; norm_num
  have hvv' : v * conj v = 1 := by rw [mul_comm]; exact hvv
  constructor
  · simp only [nsq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_mul,
      Complex.normSq_ofReal]
    have : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv]; norm_num
    rw [this]; nlinarith [hab]
  · simp only [form, Py, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    have e1 : ((a : ℂ) + (b : ℂ)) ^ 2 = 2 * (t : ℂ) := by exact_mod_cast hab2
    linear_combination ((a : ℂ) ^ 2 / 2 + (a : ℂ) * (b : ℂ)) * hvv + (1 / 2 : ℂ) * e1

theorem ymatR_unitary (r v : ℂ) (hr : r * r = 1 / 2) (hrc : conj r = r) (hvv : conj v * v = 1) :
    (ymatR r v)ᴴ * ymatR r v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hrc] <;>
    first
      | linear_combination (r * r) * hvv + 2 * hr
      | linear_combination (-(r * r)) * hvv

theorem ymatR_Py (r v : ℂ) (hr : r * r = 1 / 2) (hrc : conj r = r) (hvv : conj v * v = 1) :
    (ymatR r v)ᴴ * Py v * ymatR r v = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hrc, Py] <;>
    first
      | linear_combination (3 / 2 * (r * r)) * hvv + 2 * hr
      | linear_combination (-(r * r) / 2) * hvv

theorem ymatR_Py_neg (r v : ℂ) (hr : r * r = 1 / 2) (hrc : conj r = r) (hvv : conj v * v = 1) :
    (ymatR r v)ᴴ * Py (-v) * ymatR r v = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hrc, Py] <;>
    first
      | linear_combination (3 / 2 * (r * r)) * hvv + 2 * hr
      | linear_combination (-(r * r) / 2) * hvv

theorem conj_unit (v : ℂ) (hv : ‖v‖ = 1) : conj v * v = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hv]; norm_num

theorem form_scal {k : ℕ} (c : Fin k → ℝ) (o : Fin k) (x : Fin 2 → ℂ) (hx : nsq x = 1) :
    (form (scal c o) x).re = c o := by
  show (form (((c o : ℝ) : ℂ) • (1 : M2)) x).re = c o
  rw [form_smul, form_one, hx]
  simp

theorem sum_split {n : ℕ} (pos : Fin n → Bool) (f g : Fin n → ℝ) (v : ℂ) :
    ∑ j, ((if pos j then f j else g j : ℝ) : ℂ) • Py (if pos j then v else -v) =
      (((∑ j, (if pos j then f j else 0)) : ℝ) : ℂ) • Py v +
      (((∑ j, (if pos j then 0 else g j)) : ℝ) : ℂ) • Py (-v) := by
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : pos j <;> simp [h]

/-- A reading whose children are scalar tuples. -/
theorem read_scal {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupStepLaws B)
    (c₁ c₂ : Fin k → ℝ) (h₁ : ∀ s, scal c₁ ∈ B s) (h₂ : ∀ s, scal c₂ ∈ B s) (s : S) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ (fun o => ((c₁ o : ℝ) : ℂ) • Py v + ((c₂ o : ℝ) : ℂ) • Py (-v)) ∈ B s := by
  obtain ⟨v, n, wR, pos, x, t, hv, hw, hx, hs1, hs2, hG⟩ := L.read s
  refine ⟨v, hv, ?_⟩
  have hmem := hG (fun j => if pos j then scal c₁ else scal c₂)
    (fun j => by split_ifs; exacts [h₁ _, h₂ _])
  convert hmem using 1
  funext o
  have e : ∀ j, (wR j * (form ((if pos j then scal c₁ else scal c₂) o) (x j)).re : ℝ) =
      (if pos j then wR j * c₁ o else wR j * c₂ o) := by
    intro j
    by_cases h : pos j
    · simp only [h, if_true]; rw [form_scal _ _ _ (hx j)]
    · simp only [h, Bool.false_eq_true, if_false]; rw [form_scal _ _ _ (hx j)]
  simp only [e]
  rw [sum_split pos (fun j => wR j * c₁ o) (fun j => wR j * c₂ o) v]
  have a1 : ∑ j, (if pos j then wR j * c₁ o else 0) = c₁ o := by
    have := congrArg (· * c₁ o) hs1
    simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul] at this
    exact this
  have a2 : ∑ j, (if pos j then 0 else wR j * c₂ o) = c₂ o := by
    have := congrArg (· * c₂ o) hs2
    simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul] at this
    exact this
  rw [a1, a2]

theorem Py_neg_eq (v : ℂ) : Py (-v) = 1 - Py v := by
  rw [← Py_add_neg v]; abel

/-- Mixing two scalar tuples with any weight: a reading whose children are turned readings. -/
theorem scal_mix {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupStepLaws B)
    (hconj : ∀ s (V : M2), Vᴴ * V = 1 → ∀ G ∈ B s, (fun o => Vᴴ * G o * V) ∈ B s)
    (c₁ c₂ : Fin k → ℝ) (h₁ : ∀ s, scal c₁ ∈ B s) (h₂ : ∀ s, scal c₂ ∈ B s)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : S) :
    scal (fun o => t * c₁ o + (1 - t) * c₂ o) ∈ B s := by
  obtain ⟨v, n, wR, pos, x, tt, hv, hw, hx, hs1, hs2, hG⟩ := L.read s
  choose v' hv' hR using fun j => read_scal L c₁ c₂ h₁ h₂ (tt j)
  have hz := fun j => zvec_props (v' j) (hv' j) t ht0 ht1
  choose Wt hWt hWtx using fun j => exists_unitary_to (x j) (zv (v' j) t) (hx j) (hz j).1
  have hmem := hG (fun j => fun o => (Wt j)ᴴ * (((c₁ o : ℝ) : ℂ) • Py (v' j) + ((c₂ o : ℝ) : ℂ) • Py (-(v' j))) * Wt j)
    (fun j => hconj _ _ (hWt j) _ (hR j))
  convert hmem using 1
  funext o
  have e : ∀ j, (wR j * (form ((Wt j)ᴴ * (((c₁ o : ℝ) : ℂ) • Py (v' j) + ((c₂ o : ℝ) : ℂ) • Py (-(v' j))) * Wt j)
      (x j)).re : ℝ) = (if pos j then wR j * (t * c₁ o + (1 - t) * c₂ o) else wR j * (t * c₁ o + (1 - t) * c₂ o)) := by
    intro j
    rw [ite_self, form_conj, hWtx j, form_add, form_smul, form_smul, Py_neg_eq, form_sub, form_one, (hz j).1, (hz j).2]
    congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.ofReal_one, zero_mul, sub_zero, mul_zero]
    ring
  simp only [e]
  rw [sum_split pos (fun j => wR j * (t * c₁ o + (1 - t) * c₂ o)) (fun j => wR j * (t * c₁ o + (1 - t) * c₂ o)) v]
  have a1 : ∑ j, (if pos j then wR j * (t * c₁ o + (1 - t) * c₂ o) else 0) = t * c₁ o + (1 - t) * c₂ o := by
    have := congrArg (· * (t * c₁ o + (1 - t) * c₂ o)) hs1
    simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul] at this
    exact this
  have a2 : ∑ j, (if pos j then 0 else wR j * (t * c₁ o + (1 - t) * c₂ o)) = t * c₁ o + (1 - t) * c₂ o := by
    have := congrArg (· * (t * c₁ o + (1 - t) * c₂ o)) hs2
    simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul] at this
    exact this
  rw [a1, a2, ← smul_add, Py_add_neg]

/-- Every scalar tuple of a probability vector is a member at every situation. -/
theorem scal_simplex {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupStepLaws B)
    (hconj : ∀ s (V : M2), Vᴴ * V = 1 → ∀ G ∈ B s, (fun o => Vᴴ * G o * V) ∈ B s)
    (c : Fin k → ℝ) (hc0 : ∀ o, 0 ≤ c o) (hc1 : ∑ o, c o = 1) (s : S) : scal c ∈ B s := by
  have key : ∀ F : Finset (Fin k), ∀ c : Fin k → ℝ, (∀ o, 0 ≤ c o) → (∀ o, o ∉ F → c o = 0) →
      ∑ o, c o = 1 → ∀ s, scal c ∈ B s := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro c _ hz h1
      exfalso
      have : ∑ o, c o = 0 := Finset.sum_eq_zero (fun o _ => hz o (Finset.notMem_empty o))
      linarith
    | insert a F ha ih =>
      intro c h0 hz h1 s
      have hle : c a ≤ 1 := h1 ▸ Finset.single_le_sum (fun o _ => h0 o) (Finset.mem_univ a)
      have hsplit : ∑ o, c o = c a + ∑ o ∈ Finset.univ.erase a, c o :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      by_cases hca : c a = 1
      · have hrest : ∑ o ∈ Finset.univ.erase a, c o = 0 := by linarith
        have hoth : ∀ o, o ≠ a → c o = 0 := fun o ho =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => h0 o)).mp hrest o (Finset.mem_erase.mpr ⟨ho, Finset.mem_univ o⟩)
        have : scal c = leafTup a := by
          funext o
          by_cases h : o = a
          · simp [scal, leafTup, h, hca]
          · simp [scal, leafTup, h, hoth o h]
        rw [this]; exact L.leaf_mem s a
      · have hlt : c a < 1 := lt_of_le_of_ne hle hca
        have hpos : 0 < 1 - c a := by linarith
        set c' : Fin k → ℝ := fun o => if o = a then 0 else c o / (1 - c a) with hc'
        have h'0 : ∀ o, 0 ≤ c' o := fun o => by
          simp only [hc']; split_ifs
          · exact le_refl 0
          · exact div_nonneg (h0 o) hpos.le
        have h'z : ∀ o, o ∉ F → c' o = 0 := fun o ho => by
          simp only [hc']; split_ifs with h
          · rfl
          · rw [hz o (fun hm => (Finset.mem_insert.mp hm).elim h ho), zero_div]
        have h'1 : ∑ o, c' o = 1 := by
          have e : ∀ o, c' o = (c o - (if o = a then c a else 0)) / (1 - c a) := fun o => by
            simp only [hc']; split_ifs with h
            · rw [h, sub_self, zero_div]
            · rw [sub_zero]
          simp only [e, div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a),
            h1, mul_inv_cancel₀ hpos.ne']
        have hc'm : ∀ s, scal c' ∈ B s := ih c' h'0 h'z h'1
        have hea : ∀ s, scal (fun o => if o = a then (1 : ℝ) else 0) ∈ B s := fun s => by
          have : scal (fun o => if o = a then (1 : ℝ) else 0) = leafTup a := by
            funext o; by_cases h : o = a <;> simp [scal, leafTup, h]
          rw [this]; exact L.leaf_mem s a
        have hmix := scal_mix L hconj _ _ hea hc'm (c a) (h0 a) hle s
        convert hmix using 2
        funext o
        simp only [hc']
        split_ifs with h
        · rw [h]; ring
        · field_simp
          ring
  exact key Finset.univ c hc0 (fun o h => absurd (Finset.mem_univ o) h) hc1 s

/-- A reading in any orthonormal basis, followed by label probabilities, is a member at every situation. -/
theorem leaf_mem {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupStepLaws B)
    (hconj : ∀ s (V : M2), Vᴴ * V = 1 → ∀ G ∈ B s, (fun o => Vᴴ * G o * V) ∈ B s)
    (Q : M2) (hQ : Q * Qᴴ = 1) (g₀ g₁ : Fin k → ℝ)
    (h00 : ∀ o, 0 ≤ g₀ o) (h01 : ∑ o, g₀ o = 1) (h10 : ∀ o, 0 ≤ g₁ o) (h11 : ∑ o, g₁ o = 1) (s : S) :
    (fun o => Q * !![((g₀ o : ℝ) : ℂ), 0; 0, ((g₁ o : ℝ) : ℂ)] * Qᴴ) ∈ B s := by
  obtain ⟨v, hv, hR⟩ := read_scal L g₀ g₁ (scal_simplex L hconj g₀ h00 h01) (scal_simplex L hconj g₁ h10 h11) s
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hrdef
  have hr : r * r = 1 / 2 := by
    rw [hrdef, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hrc : conj r = r := Complex.conj_ofReal _
  have hvv := conj_unit v hv
  have hY := ymatR_unitary r v hr hrc hvv
  have hW : (ymatR r v * Qᴴ)ᴴ * (ymatR r v * Qᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (ymatR r v)ᴴ,
      hY, Matrix.one_mul, hQ]
  have hmem := hconj s _ hW _ hR
  convert hmem using 1
  funext o
  have hD : (ymatR r v)ᴴ * (((g₀ o : ℝ) : ℂ) • Py v + ((g₁ o : ℝ) : ℂ) • Py (-v)) * ymatR r v =
      !![((g₀ o : ℝ) : ℂ), 0; 0, ((g₁ o : ℝ) : ℂ)] := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      ymatR_Py r v hr hrc hvv, ymatR_Py_neg r v hr hrc hvv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← hD, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

end APFOne.Core
