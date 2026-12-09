/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 302, 2026-11-29; not gated, not reviewed)
name: APFOne_the_tuple_laws_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation
title: The tuple laws and a weak reading of a strength from a third to two thirds, other than a half, hold every POVM
 at every situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". Sib's M1 Def (b9594b98) and M2 Thm (631e83b9: tup_turn_closed, rotation_by_retry), her MSG_257 (20:17)
 and MSG_258 (20:30). This seat's MSG_259 (20:45) and pass 301 (rows 163 and 164), whose split, leaf and bound lemmas
 this file uses.
status: Theorems over Sib's tuple laws and M2. No conjugation of members is assumed: only turns about the third axis
 touch members, and every other rotation is of targets, by Sib's rotation_by_retry. Nothing is derived from the
 inputs.
statement: in words.
 Throughout, B meets Sib's tuple laws (TupLaws).
 1. (form_Py_expand, half_turn) For every unit vector x and every v', some turn u makes Py (v' u) read x with chance
    one half.
 2. (scal_half, scal_dyadic, scal_mix2, scal_simplex2) If scal c₁ and scal c₂ are members everywhere, so is their
    half, by a reading whose children are turned readings; so is every dyadic weighting, and, by closure, every
    weighting with |c₁ o − c₂ o| ≤ 1. Hence scal c is a member everywhere for every probability vector c.
 3. (Qbal, leaf_mem2) If a unitary Q has |Q 0 0|² = 1/2, it takes the coordinate halves to the halves of the reading
    Py w, w = 2 Q 0 0 conj (Q 1 0); then o ↦ Q diag(g₀ o, g₁ o) Qᴴ is a member everywhere, for probability vectors
    g₀ and g₁: the reading at the situation, with scalar children, turned.
 4. (povm_diag_le, leaf_err, leaf_fin) If Q's basis makes the rows of Qᴴ K orthogonal and is balanced, then for every
    POVM E there is a member F with every outcome's Kᴴ (E o − F o) K Small to 4 |det K|.
 5. (star_form, pcf_of_povm, row_cs, nsq_map_le, small_leaf, crude_leaf) Every POVM is met by a leaf tuple at
    2 tr(Kᴴ K), outcome by outcome.
 6. (diag_of_unitary, diag_comm_wk, povm_conj, norm_det2_left, trace_left, wk_ct, norm_det2_D) Bookkeeping: a
    unitary with nought above the diagonal is diagonal and commutes with the weak maps; unitaries keep POVMs, |det K|
    and tr(Kᴴ K).
 7. (core_bound2) For p in [1/3, 1/2), HasWeak B p, every n, situation s, POVM E, map K and ε > 0, there is a member F
    at s with every outcome's Kᴴ (E o − F o) K Small to 4 |det K| λⁿ + ε, where λ = 2 √p √(1 − p). Each level is
    Sib's rotation_by_retry: the leaf on pairs whose map has a balanced singular basis, the step on pairs that split
    exactly along the third axis, with the branch's turn put into the child's target.
 8. (tuple_laws_and_a_weak_reading_hold_every_POVM) For p in [1/3, 2/3] other than 1/2 and HasWeak B p: for every
    situation s and every E with each E o PCf and Σₒ E o = 1, E is in B s.
note: This is M3, the core, of Sib's plan (NOTE of 15:55), over M1 and M2 alone. The world's weak gadget has strength
 2/3 (row 159); writing its branches in the weak law's shape is M4's. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_tuple_laws_with_conjugation_by_every_unitary_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation
import Theorems.Thm_APFSib_under_the_tuple_laws_every_set_is_closed_under_turns_and_a_class_of_targets_met_once_ready_is_met_everywhere_by_retrying_two_quarter_steps_with_the_sign_aimed

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple
open scoped ComplexConjugate

namespace APFOne.Core


theorem form_Py_expand (w : ℂ) (x : Fin 2 → ℂ) :
    form (Py w) x = (1 / 2 : ℂ) * (conj (x 0) * x 0 + conj (x 1) * x 1) +
      (1 / 2 : ℂ) * (conj (x 0) * w * x 1 + conj (conj (x 0) * w * x 1)) := by
  simp [form, Py, Fin.sum_univ_two, map_mul]
  ring

/-- Some turn makes the reading along `v' u` read a unit vector with chance a half. -/
theorem half_turn (x : Fin 2 → ℂ) (hx : nsq x = 1) (v' : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ form (Py (v' * u)) x = (1 / 2 : ℂ) := by
  have h1 := nsq_eq x hx
  set z : ℂ := conj (x 0) * v' * x 1
  by_cases hz : z = 0
  · refine ⟨1, by simp, ?_⟩
    rw [form_Py_expand, mul_one, h1]
    have : conj (x 0) * v' * x 1 = 0 := hz
    rw [this]; simp
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
    refine ⟨Complex.I * conj z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, div_self (norm_ne_zero_iff.mpr hz)]
    · rw [form_Py_expand, h1]
      have e : conj (x 0) * (v' * (Complex.I * conj z / (‖z‖ : ℂ))) * x 1 = Complex.I * (‖z‖ : ℂ) := by
        have : conj (x 0) * (v' * (Complex.I * conj z / (‖z‖ : ℂ))) * x 1 = Complex.I * (z * conj z) / (‖z‖ : ℂ) := by
          simp only [z]; ring
        rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        field_simp
        push_cast; ring
      rw [e, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring

/-- Halving two scalar tuples: a reading whose children are turned readings. Only turns are used. -/
theorem scal_half {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
    (c₁ c₂ : Fin k → ℝ) (h₁ : ∀ s, scal c₁ ∈ B s) (h₂ : ∀ s, scal c₂ ∈ B s) (s : S) :
    scal (fun o => (c₁ o + c₂ o) / 2) ∈ B s := by
  obtain ⟨v, n, wR, pos, x, tt, hv, hw, hx, hs1, hs2, hG⟩ := L.read s
  choose v' hv' hR using fun j => read_scal L.toTupStepLaws c₁ c₂ h₁ h₂ (tt j)
  choose u hu hux using fun j => half_turn (x j) (hx j) (v' j)
  have hmem := hG (fun j => fun o => (D (u j))ᴴ * (((c₁ o : ℝ) : ℂ) • Py (v' j) + ((c₂ o : ℝ) : ℂ) • Py (-(v' j))) *
      D (u j))
    (fun j => tup_turn_closed L (tt j) _ (hR j) (u j) (hu j))
  convert hmem using 1
  funext o
  have e : ∀ j, (wR j * (form ((D (u j))ᴴ * (((c₁ o : ℝ) : ℂ) • Py (v' j) + ((c₂ o : ℝ) : ℂ) • Py (-(v' j))) *
      D (u j)) (x j)).re : ℝ) = (if pos j then wR j * ((c₁ o + c₂ o) / 2) else wR j * ((c₁ o + c₂ o) / 2)) := by
    intro j
    rw [ite_self, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Py_conj _ _ (hu j), Py_conj _ _ (hu j), form_add, form_smul, form_smul, neg_mul, Py_neg_eq, form_sub, form_one,
      hx j, hux j]
    congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.ofReal_one, zero_mul, sub_zero]
    norm_num
    ring
  simp only [e]
  rw [sum_split pos (fun j => wR j * ((c₁ o + c₂ o) / 2)) (fun j => wR j * ((c₁ o + c₂ o) / 2)) v]
  have a1 : ∑ j, (if pos j then wR j * ((c₁ o + c₂ o) / 2) else 0) = (c₁ o + c₂ o) / 2 := by
    have := congrArg (· * ((c₁ o + c₂ o) / 2)) hs1
    simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul] at this
    exact this
  have a2 : ∑ j, (if pos j then 0 else wR j * ((c₁ o + c₂ o) / 2)) = (c₁ o + c₂ o) / 2 := by
    have := congrArg (· * ((c₁ o + c₂ o) / 2)) hs2
    simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul] at this
    exact this
  rw [a1, a2, ← smul_add, Py_add_neg]

/-- Dyadic weights, by halving. -/
theorem scal_dyadic {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
    (c₁ c₂ : Fin k → ℝ) (h₁ : ∀ s, scal c₁ ∈ B s) (h₂ : ∀ s, scal c₂ ∈ B s) (m : ℕ) :
    ∀ a : ℕ, a ≤ 2 ^ m → ∀ s,
      scal (fun o => (a / 2 ^ m : ℝ) * c₁ o + (1 - (a / 2 ^ m : ℝ)) * c₂ o) ∈ B s := by
  induction m with
  | zero =>
    intro a ha s
    interval_cases a
    · convert h₂ s using 2; funext o; simp
    · convert h₁ s using 2; funext o; simp
  | succ m ih =>
    intro a ha s
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hb' : b ≤ 2 ^ m := by rw [pow_succ] at ha; omega
      convert ih b hb' s using 3 with o
      subst hb; push_cast; rw [pow_succ]; field_simp; ring
    · have hb1 : b + 1 ≤ 2 ^ m := by rw [pow_succ] at ha; omega
      have hb0 : b ≤ 2 ^ m := by omega
      have := scal_half L _ _ (ih b hb0) (ih (b + 1) hb1) s
      convert this using 3 with o
      subst hb; push_cast; rw [pow_succ]; field_simp; ring

/-- Any weight, by closure. -/
theorem scal_mix2 {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
    (c₁ c₂ : Fin k → ℝ) (h₁ : ∀ s, scal c₁ ∈ B s) (h₂ : ∀ s, scal c₂ ∈ B s) (hb : ∀ o, |c₁ o - c₂ o| ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : S) :
    scal (fun o => t * c₁ o + (1 - t) * c₂ o) ∈ B s := by
  apply L.closed
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  set a := ⌊t * 2 ^ m⌋₊ with ha
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hfl1 : (a : ℝ) ≤ t * 2 ^ m := Nat.floor_le (by positivity)
  have hfl2 : t * 2 ^ m < a + 1 := Nat.lt_floor_add_one _
  have hale : a ≤ 2 ^ m := by
    have : (a : ℝ) ≤ 2 ^ m := hfl1.trans (by nlinarith)
    exact_mod_cast this
  refine ⟨_, scal_dyadic L c₁ c₂ h₁ h₂ m a hale s, fun o => ?_⟩
  have e : scal (fun o => (a / 2 ^ m : ℝ) * c₁ o + (1 - (a / 2 ^ m : ℝ)) * c₂ o) o -
      scal (fun o => t * c₁ o + (1 - t) * c₂ o) o = ((((a / 2 ^ m : ℝ) - t) * (c₁ o - c₂ o) : ℝ) : ℂ) • (1 : M2) := by
    simp only [scal, ← sub_smul, ← Complex.ofReal_sub]
    congr 2; ring
  rw [e]
  apply small_scalar
  have hd : |(a / 2 ^ m : ℝ) - t| ≤ (1 / 2) ^ m := by
    have hlo : (a : ℝ) / 2 ^ m ≤ t := by rw [div_le_iff₀ h2]; linarith
    have hhi : t ≤ (a : ℝ) / 2 ^ m + 1 / 2 ^ m := by
      rw [← add_div, le_div_iff₀ h2]; linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith), div_pow, one_pow]
    linarith
  rw [abs_mul]
  calc |(a / 2 ^ m : ℝ) - t| * |c₁ o - c₂ o| ≤ (1 / 2) ^ m * 1 :=
        mul_le_mul hd (hb o) (abs_nonneg _) (by positivity)
    _ ≤ δ := by linarith

/-- Every scalar tuple of a probability vector is a member at every situation, by turns only. -/
theorem scal_simplex2 {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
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
        have hc'le : ∀ o, c' o ≤ 1 := fun o => h'1 ▸ Finset.single_le_sum (fun o _ => h'0 o) (Finset.mem_univ o)
        have hbd : ∀ o, |(if o = a then (1 : ℝ) else 0) - c' o| ≤ 1 := fun o => by
          rw [abs_le]; constructor <;> split_ifs <;> linarith [h'0 o, hc'le o]
        have hmix := scal_mix2 L _ _ hea hc'm hbd (c a) (h0 a) hle s
        convert hmix using 2
        funext o
        simp only [hc']
        split_ifs with h
        · rw [h]; ring
        · field_simp
          ring
  exact key Finset.univ c hc0 (fun o h => absurd (Finset.mem_univ o) h) hc1 s

/-- A unitary with a balanced first column takes the coordinate halves to a reading's halves. -/
theorem Qbal (Q : M2) (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1) (hb : Complex.normSq (Q 0 0) = 1 / 2) :
    ‖2 * Q 0 0 * conj (Q 1 0)‖ = 1 ∧ ∀ g₀ g₁ : ℂ,
      Q * !![g₀, 0; 0, g₁] * Qᴴ = g₀ • Py (2 * Q 0 0 * conj (Q 1 0)) + g₁ • Py (-(2 * Q 0 0 * conj (Q 1 0))) := by
  have r00 := congrFun (congrFun hQ2 0) 0
  have r01 := congrFun (congrFun hQ2 0) 1
  have r11 := congrFun (congrFun hQ2 1) 1
  have c00 := congrFun (congrFun hQ1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at r00 r01 r11 c00
  have a : Q 0 0 * conj (Q 0 0) = 1 / 2 := by
    rw [Complex.mul_conj, hb]; norm_num
  have a' : conj (Q 0 0) * Q 0 0 = 1 / 2 := by rw [mul_comm]; exact a
  have b10 : conj (Q 1 0) * Q 1 0 = 1 / 2 := by linear_combination c00 - a'
  have b10' : Q 1 0 * conj (Q 1 0) = 1 / 2 := by rw [mul_comm]; exact b10
  have b01 : Q 0 1 * conj (Q 0 1) = 1 / 2 := by linear_combination r00 - a
  have b11 : Q 1 1 * conj (Q 1 1) = 1 / 2 := by linear_combination r11 - b10'
  have horth' : Q 1 0 * conj (Q 0 0) + Q 1 1 * conj (Q 0 1) = 0 := by
    have := congrArg conj r01
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at this
    linear_combination this
  constructor
  · have e2 : Complex.normSq (Q 1 0) = 1 / 2 := by
      have := congrArg Complex.re b10
      rw [mul_comm, Complex.mul_conj] at this
      simpa using this
    have n1 : ‖Q 0 0‖ ^ 2 = 1 / 2 := by rw [← Complex.normSq_eq_norm_sq, hb]
    have n2 : ‖Q 1 0‖ ^ 2 = 1 / 2 := by rw [← Complex.normSq_eq_norm_sq, e2]
    have hn : ‖2 * Q 0 0 * conj (Q 1 0)‖ ^ 2 = 1 := by
      have : ‖2 * Q 0 0 * conj (Q 1 0)‖ ^ 2 = ‖(2 : ℂ)‖ ^ 2 * ‖Q 0 0‖ ^ 2 * ‖Q 1 0‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_conj]; ring
      rw [this, n1, n2]; norm_num
    have h0 : 0 ≤ ‖2 * Q 0 0 * conj (Q 1 0)‖ := norm_nonneg _
    nlinarith
  · intro g₀ g₁
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Py]
    · linear_combination g₀ * a + g₁ * b01
    · linear_combination g₁ * r01
    · linear_combination g₁ * horth'
    · linear_combination g₀ * b10' + g₁ * b11

/-- A reading in a balanced basis, followed by label probabilities, is a member: the reading, turned. -/
theorem leaf_mem2 {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
    (Q : M2) (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1) (hb : Complex.normSq (Q 0 0) = 1 / 2) (g₀ g₁ : Fin k → ℝ)
    (h00 : ∀ o, 0 ≤ g₀ o) (h01 : ∑ o, g₀ o = 1) (h10 : ∀ o, 0 ≤ g₁ o) (h11 : ∑ o, g₁ o = 1) (s : S) :
    (fun o => Q * !![((g₀ o : ℝ) : ℂ), 0; 0, ((g₁ o : ℝ) : ℂ)] * Qᴴ) ∈ B s := by
  obtain ⟨v, hv, hR⟩ := read_scal L.toTupStepLaws g₀ g₁ (scal_simplex2 L g₀ h00 h01) (scal_simplex2 L g₁ h10 h11) s
  obtain ⟨hw, hQd⟩ := Qbal Q hQ1 hQ2 hb
  set w : ℂ := 2 * Q 0 0 * conj (Q 1 0)
  have hvv : v * conj v = 1 := by rw [mul_comm]; exact conj_unit v hv
  have hr : ‖w * conj v‖ = 1 := by rw [norm_mul, Complex.norm_conj, hw, hv, one_mul]
  have hmem := tup_turn_closed L s _ hR (w * conj v) hr
  convert hmem using 1
  funext o
  rw [hQd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Py_conj _ _ hr, Py_conj _ _ hr]
  have e1 : v * (w * conj v) = w := by rw [mul_left_comm, hvv, mul_one]
  have e2 : -v * (w * conj v) = -w := by rw [neg_mul, e1]
  rw [e1, e2]

theorem povm_diag_le {k : ℕ} (E : Fin k → M2) (hP : ∀ o x, 0 ≤ (form (E o) x).re) (hS : ∑ o, E o = 1) (o : Fin k) :
    (E o 0 0).re ≤ 1 ∧ (E o 1 1).re ≤ 1 := by
  have key : ∀ x : Fin 2 → ℂ, nsq x = 1 → (form (E o) x).re ≤ 1 := fun x hx => by
    have h1 : ∑ o', (form (E o') x).re = 1 := by
      rw [← Complex.re_sum, ← APFSib.Steering.form_finsum, hS, form_one, hx]; simp
    rw [← h1]
    exact Finset.single_le_sum (f := fun o' => (form (E o') x).re) (fun o' _ => hP o' x) (Finset.mem_univ o)
  constructor
  · have := key ![1, 0] (by simp [nsq, Fin.sum_univ_two]); rwa [form_e0] at this
  · have := key ![0, 1] (by simp [nsq, Fin.sum_univ_two]); rwa [form_e1] at this

/-- The leaf's error, in a given singular basis, as Small. -/
theorem leaf_err {k : ℕ} (K Q : M2) (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1)
    (horth : (Qᴴ * K) 0 0 * conj ((Qᴴ * K) 1 0) + (Qᴴ * K) 0 1 * conj ((Qᴴ * K) 1 1) = 0)
    (E : Fin k → M2) (hH : ∀ o, (E o)ᴴ = E o) (hP : ∀ o x, 0 ≤ (form (E o) x).re) (hS : ∑ o, E o = 1) (o : Fin k) :
    Small (4 * ‖WeakSplit.det2 K‖) (Kᴴ * (E o - Q * WeakSplit.dephase (Qᴴ * E o * Q) * Qᴴ) * K) := by
  obtain ⟨cH, cP⟩ := WeakSplit.conj_pos Q (E o) (hH o) (fun v => hP o v)
  have hdet : ‖WeakSplit.det2 (Qᴴ * K)‖ = ‖WeakSplit.det2 K‖ := by
    rw [WeakSplit.det2_mul, norm_mul, WeakSplit.norm_det2_unitary Q hQ1, one_mul]
  have htr : ((Qᴴ * E o * Q) 0 0).re + ((Qᴴ * E o * Q) 1 1).re ≤ 2 := by
    rw [← Complex.add_re, WeakSplit.trace_conj (E o) Q hQ2, Complex.add_re]
    have := povm_diag_le E hP hS o
    linarith [this.1, this.2]
  have hent : ∀ i j, ‖(Kᴴ * (E o - Q * WeakSplit.dephase (Qᴴ * E o * Q) * Qᴴ) * K) i j‖ ≤
      2 * ‖WeakSplit.det2 K‖ := fun i j => by
    rw [WeakSplit.conj_identity K (E o) Q hQ2]
    calc _ ≤ ‖WeakSplit.det2 (Qᴴ * K)‖ * (((Qᴴ * E o * Q) 0 0).re + ((Qᴴ * E o * Q) 1 1).re) :=
          WeakSplit.leaf_entry_le _ _ horth cH cP i j
      _ ≤ ‖WeakSplit.det2 K‖ * 2 := by rw [hdet]; exact mul_le_mul_of_nonneg_left htr (norm_nonneg _)
      _ = 2 * ‖WeakSplit.det2 K‖ := by ring
  have := small_of_entries _ _ hent
  exact small_mono this (by linarith)

theorem star_form (M : M2) (x : Fin 2 → ℂ) : star (form M x) = form Mᴴ x := by
  simp [form, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring

theorem pcf_of_povm {k : ℕ} (E : Fin k → M2) (hH : ∀ o, (E o)ᴴ = E o) (hP : ∀ o x, 0 ≤ (form (E o) x).re)
    (hS : ∑ o, E o = 1) (o : Fin k) : PCf (E o) := by
  intro x
  refine ⟨?_, hP o x, ?_⟩
  · have h := star_form (E o) x
    rw [hH o] at h
    have := congrArg Complex.im h
    simp at this; linarith
  · have h1 : ∑ o', (form (E o') x).re = nsq x := by
      rw [← Complex.re_sum, ← APFSib.Steering.form_finsum, hS, form_one]; simp
    rw [← h1]
    exact Finset.single_le_sum (f := fun o' => (form (E o') x).re) (fun o' _ => hP o' x) (Finset.mem_univ o)

theorem row_cs (a b x0 x1 : ℂ) :
    ‖a * x0 + b * x1‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
  have h1 : ‖a * x0 + b * x1‖ ≤ ‖a‖ * ‖x0‖ + ‖b‖ * ‖x1‖ := by
    calc _ ≤ ‖a * x0‖ + ‖b * x1‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul]
  have h0 : 0 ≤ ‖a * x0 + b * x1‖ := norm_nonneg _
  have h2 : ‖a * x0 + b * x1‖ ^ 2 ≤ (‖a‖ * ‖x0‖ + ‖b‖ * ‖x1‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖a‖ * ‖x1‖ - ‖b‖ * ‖x0‖)]

/-- A map moves a vector's size by at most its trace of Kᴴ K. -/
theorem nsq_map_le (K : M2) (x : Fin 2 → ℂ) :
    nsq (K *ᵥ x) ≤ ((Kᴴ * K) 0 0 + (Kᴴ * K) 1 1).re * nsq x := by
  have hn : ∀ y : Fin 2 → ℂ, nsq y = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := fun y => by
    simp [nsq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  have ht : ((Kᴴ * K) 0 0 + (Kᴴ * K) 1 1).re = (‖K 0 0‖ ^ 2 + ‖K 0 1‖ ^ 2) + (‖K 1 0‖ ^ 2 + ‖K 1 1‖ ^ 2) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.add_re]
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  rw [hn, hn, ht]
  have r0 := row_cs (K 0 0) (K 0 1) (x 0) (x 1)
  have r1 := row_cs (K 1 0) (K 1 1) (x 0) (x 1)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [r0, r1]

theorem small_leaf {k : ℕ} (o0 o : Fin k) : Small 1 (leafTup o0 o) := by
  unfold leafTup
  split_ifs
  · intro x; rw [form_one]; simp [abs_of_nonneg (nsq_nonneg x)]
  · exact small_zero 1 (by norm_num)

/-- The crude bound: any POVM is met by a leaf tuple at twice the trace of Kᴴ K. -/
theorem crude_leaf {k : ℕ} (E : Fin k → M2) (hH : ∀ o, (E o)ᴴ = E o) (hP : ∀ o x, 0 ≤ (form (E o) x).re)
    (hS : ∑ o, E o = 1) (o0 : Fin k) (K : M2) (o : Fin k) :
    Small (2 * ((Kᴴ * K) 0 0 + (Kᴴ * K) 1 1).re) (Kᴴ * (E o - leafTup o0 o) * K) := by
  have hX : Small 2 (E o - leafTup o0 o) := by
    have := small_add (small_of_PCf (pcf_of_povm E hH hP hS o)) (small_neg (small_leaf o0 o))
    rw [← sub_eq_add_neg] at this
    exact small_mono this (by norm_num)
  intro x
  rw [form_conj]
  calc ‖form (E o - leafTup o0 o) (K *ᵥ x)‖ ≤ 2 * nsq (K *ᵥ x) := hX _
    _ ≤ 2 * (((Kᴴ * K) 0 0 + (Kᴴ * K) 1 1).re * nsq x) := by
        have := nsq_map_le K x; linarith
    _ = _ := by ring

/-- A unitary with nought above the diagonal is diagonal. -/
theorem diag_of_unitary (W : M2) (hW : Wᴴ * W = 1) (h01 : W 0 1 = 0) :
    W 1 0 = 0 ∧ Complex.normSq (W 0 0) = 1 := by
  have e00 := congrFun (congrFun hW 0) 0
  have e01 := congrFun (congrFun hW 0) 1
  have e11 := congrFun (congrFun hW 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h01] at e00 e01 e11
  have h11 : W 1 1 ≠ 0 := by
    intro h; rw [h] at e11; simp at e11
  have h10 : W 1 0 = 0 := by
    rcases e01 with h | h
    · simpa using h
    · exact absurd h h11
  refine ⟨h10, ?_⟩
  rw [h10] at e00
  have := congrArg Complex.re e00
  rw [← Complex.normSq_eq_conj_mul_self] at this
  simpa using this

theorem diag_comm_wk (W : M2) (h01 : W 0 1 = 0) (h10 : W 1 0 = 0) (p : ℝ) (b : Bool) :
    W * wk p b = wk p b * W := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [wk, Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;> ring

theorem povm_conj {k : ℕ} (E : Fin k → M2) (W : M2) (hW : Wᴴ * W = 1)
    (h : (∀ o, (E o)ᴴ = E o) ∧ (∀ o x, 0 ≤ (form (E o) x).re) ∧ ∑ o, E o = 1) :
    (∀ o, (W * E o * Wᴴ)ᴴ = W * E o * Wᴴ) ∧ (∀ o x, 0 ≤ (form (W * E o * Wᴴ) x).re) ∧
      ∑ o, W * E o * Wᴴ = 1 := by
  obtain ⟨hH, hP, hS⟩ := h
  refine ⟨fun o => ?_, fun o x => ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  · have := hP o (Wᴴ *ᵥ x)
    rwa [← form_conj, Matrix.conjTranspose_conjTranspose] at this
  · rw [← Finset.sum_mul, ← Finset.mul_sum, hS, Matrix.mul_one, unitary_comm W hW]

theorem norm_det2_left (W K : M2) (hW : Wᴴ * W = 1) : ‖WeakSplit.det2 (W * K)‖ = ‖WeakSplit.det2 K‖ := by
  have h2 := WeakSplit.norm_det2_unitary Wᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary_comm W hW)
  rw [Matrix.conjTranspose_conjTranspose] at h2
  rw [WeakSplit.det2_mul, norm_mul, h2, one_mul]

theorem trace_left (W K : M2) (hW : Wᴴ * W = 1) :
    ((W * K)ᴴ * (W * K)) 0 0 + ((W * K)ᴴ * (W * K)) 1 1 = (Kᴴ * K) 0 0 + (Kᴴ * K) 1 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]

theorem wk_ct (p : ℝ) (b : Bool) : (wk p b)ᴴ = wk p b := by
  ext i j; cases b <;> fin_cases i <;> fin_cases j <;> simp [wk, Matrix.conjTranspose_apply]

theorem norm_det2_D (u : ℂ) (hu : ‖u‖ = 1) : ‖WeakSplit.det2 (D u)‖ = 1 := by
  simp [WeakSplit.det2, D, hu]

/-- The leaf, for a pair whose map has a balanced singular basis. -/
theorem leaf_fin {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
    (K Q : M2) (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1)
    (horth : (Qᴴ * K) 0 0 * conj ((Qᴴ * K) 1 0) + (Qᴴ * K) 0 1 * conj ((Qᴴ * K) 1 1) = 0)
    (hb : Complex.normSq (Q 0 0) = 1 / 2)
    (E : Fin k → M2) (hH : ∀ o, (E o)ᴴ = E o) (hP : ∀ o x, 0 ≤ (form (E o) x).re) (hS : ∑ o, E o = 1) (s : S) :
    ∃ F ∈ B s, ∀ o, Small (4 * ‖WeakSplit.det2 K‖) (Kᴴ * (E o - F o) * K) := by
  have hMH : ∀ o, (Qᴴ * E o * Q)ᴴ = Qᴴ * E o * Q := fun o => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  have hre : ∀ o (b : Fin 2), (((Qᴴ * E o * Q) b b).re : ℂ) = (Qᴴ * E o * Q) b b := fun o b => by
    have := congrFun (congrFun (hMH o) b) b
    rw [Matrix.conjTranspose_apply] at this
    apply Complex.ext
    · simp
    · have h2 := congrArg Complex.im this
      simp at h2
      simp; linarith
  have hge : ∀ o (b : Fin 2), 0 ≤ ((Qᴴ * E o * Q) b b).re := fun o b => by
    fin_cases b
    · have := hP o (Q *ᵥ ![1, 0])
      rwa [← form_conj, form_e0] at this
    · have := hP o (Q *ᵥ ![0, 1])
      rwa [← form_conj, form_e1] at this
  have hsum : ∀ b : Fin 2, ∑ o, ((Qᴴ * E o * Q) b b).re = 1 := fun b => by
    rw [← Complex.re_sum]
    have : ∑ o, (Qᴴ * E o * Q) b b = (Qᴴ * (∑ o, E o) * Q) b b := by
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    rw [this, hS, Matrix.mul_one, hQ1]
    fin_cases b <;> simp
  have hmem := leaf_mem2 L Q hQ1 hQ2 hb (fun o => ((Qᴴ * E o * Q) 0 0).re) (fun o => ((Qᴴ * E o * Q) 1 1).re)
    (fun o => hge o 0) (hsum 0) (fun o => hge o 1) (hsum 1) s
  refine ⟨fun o => Q * WeakSplit.dephase (Qᴴ * E o * Q) * Qᴴ, ?_, fun o => leaf_err K Q hQ1 hQ2 horth E hH hP hS o⟩
  convert hmem using 3 with o
  simp only [WeakSplit.dephase, hre]

/-- The induction over the tuple laws alone: rotations are done on targets by retrying (Sib's M2). -/
theorem core_bound2 {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)} (L : TupLaws B)
    (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p < 1 / 2) (hW : HasWeak B p) (n : ℕ) :
    ∀ s (E : Fin k → M2) (K : M2), ((∀ o, (E o)ᴴ = E o) ∧ (∀ o x, 0 ≤ (form (E o) x).re) ∧ ∑ o, E o = 1) →
      ∀ ε : ℝ, 0 < ε → ∃ F ∈ B s, ∀ o,
        Small (4 * ‖WeakSplit.det2 K‖ * (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ n + ε) (Kᴴ * (E o - F o) * K) := by
  let T : (Fin k → M2) → M2 → Prop := fun E _ =>
    (∀ o, (E o)ᴴ = E o) ∧ (∀ o x, 0 ≤ (form (E o) x).re) ∧ ∑ o, E o = 1
  have hT : ∀ E K W, T E K → Wᴴ * W = 1 → T (fun o => W * E o * Wᴴ) (W * K) :=
    fun E _ W h hW => povm_conj E W hW h
  let C : M2 → ℝ := fun K => 2 * ((Kᴴ * K) 0 0 + (Kᴴ * K) 1 1).re
  have hC : ∀ K W, Wᴴ * W = 1 → C (W * K) = C K := fun K W hW => by
    simp only [C]; rw [trace_left W K hW]
  have hcrude : ∀ s E K, T E K → ∃ F ∈ B s, ∀ o, Small (C K) (Kᴴ * (E o - F o) * K) := by
    intro s E K hE
    obtain ⟨hH, hP, hS⟩ := hE
    by_cases hk : k = 0
    · subst hk
      exfalso
      have := congrFun (congrFun hS 0) 0
      simp at this
    · exact ⟨leafTup ⟨0, Nat.pos_of_ne_zero hk⟩, L.leaf_mem s _,
        fun o => crude_leaf E hH hP hS _ K o⟩
  induction n with
  | zero =>
    intro s E K hE ε hε
    let Rd : (Fin k → M2) → M2 → Prop := fun _ K => ∃ Q : M2, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      (Qᴴ * K) 0 0 * conj ((Qᴴ * K) 1 0) + (Qᴴ * K) 0 1 * conj ((Qᴴ * K) 1 1) = 0 ∧
      Complex.normSq (Q 0 0) = 1 / 2
    have hRd : ∀ E K W, Rd E K → Wᴴ * W = 1 → W 0 1 = 0 → Rd (fun o => W * E o * Wᴴ) (W * K) := by
      intro E K W ⟨Q, hQ1, hQ2, horth, hb⟩ hW h01
      obtain ⟨h10, hn⟩ := diag_of_unitary W hW h01
      have e : (W * Q)ᴴ * (W * K) = Qᴴ * K := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
      refine ⟨W * Q, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hQ1]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ2, Matrix.one_mul,
          unitary_comm W hW]
      · rw [e]; exact horth
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h01, Complex.normSq_mul, hn, hb]
    have hready : ∀ E K, T E K → ∃ V : M2, Vᴴ * V = 1 ∧ Rd (fun o => V * E o * Vᴴ) (V * K) := by
      intro E K _
      obtain ⟨Q, hQ1, hQ2, horth⟩ := WeakSplit.singular_basis K
      set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hrdef
      have hr : r * r = 1 / 2 := by
        rw [hrdef, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
      have hrc : conj r = r := Complex.conj_ofReal _
      have hY := ymatR_unitary r 1 hr hrc (by simp)
      refine ⟨ymatR r 1 * Qᴴ, ?_, ymatR r 1, hY, unitary_comm _ hY, ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (ymatR r 1)ᴴ, hY, Matrix.one_mul, hQ2]
      · have e : (ymatR r 1)ᴴ * (ymatR r 1 * Qᴴ * K) = Qᴴ * K := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, Matrix.one_mul]
        rw [e]; exact horth
      · simp only [ymatR, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
          Matrix.cons_val_fin_one, mul_one]
        rw [hrdef, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have he : ∀ K W, Wᴴ * W = 1 → (fun K => 4 * ‖WeakSplit.det2 K‖ + ε / 2) (W * K) =
        (fun K => 4 * ‖WeakSplit.det2 K‖ + ε / 2) K := fun K W hW => by
      simp only [norm_det2_left W K hW]
    have hfin : ∀ s E K, T E K → Rd E K → ∃ F ∈ B s, ∀ o,
        Small ((fun K => 4 * ‖WeakSplit.det2 K‖ + ε / 2) K) (Kᴴ * (E o - F o) * K) := by
      intro s E K ⟨hH, hP, hS⟩ ⟨Q, hQ1, hQ2, horth, hb⟩
      obtain ⟨F, hF, hFb⟩ := leaf_fin L K Q hQ1 hQ2 horth hb E hH hP hS s
      exact ⟨F, hF, fun o => small_mono (hFb o) (by linarith)⟩
    obtain ⟨F, hF, hFb⟩ := rotation_by_retry L T Rd (fun K => 4 * ‖WeakSplit.det2 K‖ + ε / 2) C hT hRd hready he hC
      hfin hcrude s E K hE (ε / 2) (by linarith)
    exact ⟨F, hF, fun o => small_mono (hFb o) (by simp only [pow_zero, mul_one]; linarith)⟩
  | succ n ih =>
    intro s E K hE ε hε
    set lam := 2 * Real.sqrt p * Real.sqrt (1 - p) with hlam
    let Rd : (Fin k → M2) → M2 → Prop := fun E _ => ∃ G₁ G₂ : Fin k → M2,
      ((∀ o, (G₁ o)ᴴ = G₁ o) ∧ (∀ o x, 0 ≤ (form (G₁ o) x).re) ∧ ∑ o, G₁ o = 1) ∧
      ((∀ o, (G₂ o)ᴴ = G₂ o) ∧ (∀ o x, 0 ≤ (form (G₂ o) x).re) ∧ ∑ o, G₂ o = 1) ∧
      ∀ o, E o = (wk p true)ᴴ * G₁ o * wk p true + (wk p false)ᴴ * G₂ o * wk p false
    have hRd : ∀ E K W, Rd E K → Wᴴ * W = 1 → W 0 1 = 0 → Rd (fun o => W * E o * Wᴴ) (W * K) := by
      intro E K W ⟨G₁, G₂, h1, h2, hEq⟩ hW h01
      obtain ⟨h10, _⟩ := diag_of_unitary W hW h01
      have c01 : Wᴴ 0 1 = 0 := by simp [Matrix.conjTranspose_apply, h10]
      have c10 : Wᴴ 1 0 = 0 := by simp [Matrix.conjTranspose_apply, h01]
      refine ⟨fun o => W * G₁ o * Wᴴ, fun o => W * G₂ o * Wᴴ, povm_conj G₁ W hW h1, povm_conj G₂ W hW h2,
        fun o => ?_⟩
      dsimp only
      rw [hEq o, Matrix.mul_add, Matrix.add_mul, wk_ct, wk_ct]
      have c1 : ∀ b G, W * (wk p b * G * wk p b) * Wᴴ = wk p b * (W * G * Wᴴ) * wk p b := fun b G => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diag_comm_wk W h01 h10, Matrix.mul_assoc (wk p b) W,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          ← diag_comm_wk Wᴴ c01 c10]
        simp only [Matrix.mul_assoc]
      rw [c1, c1]
    have hready : ∀ E K, T E K → ∃ V : M2, Vᴴ * V = 1 ∧ Rd (fun o => V * E o * Vᴴ) (V * K) := by
      intro E K ⟨hH, hP, hS⟩
      obtain ⟨a, G₁, G₂, ha, h1H, h1P, h1S, h2H, h2P, h2S, hEq⟩ := povm_split p hp hp2 E hH hP hS
      obtain ⟨V, hV, hVP⟩ := align_axis a ha
      obtain ⟨hK1, hK2⟩ := wk_turned p a V hV hVP
      have hV' := unitary_comm V hV
      refine ⟨V, hV, fun o => V * G₁ o * Vᴴ, fun o => V * G₂ o * Vᴴ, povm_conj G₁ V hV ⟨h1H, h1P, h1S⟩,
        povm_conj G₂ V hV ⟨h2H, h2P, h2S⟩, fun o => ?_⟩
      dsimp only
      rw [hEq o, ← hK1, ← hK2]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
      have hc : ∀ X : M2, V * (Vᴴ * X) = X := fun X => by rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
      simp only [hc, hV', Matrix.mul_one]
    have he : ∀ K W, Wᴴ * W = 1 → (fun K => 4 * ‖WeakSplit.det2 K‖ * lam ^ (n + 1) + ε / 2) (W * K) =
        (fun K => 4 * ‖WeakSplit.det2 K‖ * lam ^ (n + 1) + ε / 2) K := fun K W hW => by
      simp only [norm_det2_left W K hW]
    have hfin : ∀ s E K, T E K → Rd E K → ∃ F ∈ B s, ∀ o,
        Small ((fun K => 4 * ‖WeakSplit.det2 K‖ * lam ^ (n + 1) + ε / 2) K) (Kᴴ * (E o - F o) * K) := by
      intro s E K _ ⟨G₁, G₂, h1, h2, hEq⟩
      obtain ⟨m, w, θ, b, tt, hw0, hθ, hs1, hs2, hlaw⟩ := hW s
      let Gc : Bool → Fin k → M2 := fun c => if c then G₁ else G₂
      have hGc : ∀ c, (∀ o, (Gc c o)ᴴ = Gc c o) ∧ (∀ o x, 0 ≤ (form (Gc c o) x).re) ∧ ∑ o, Gc c o = 1 :=
        fun c => by cases c; exacts [h2, h1]
      choose Fm hFm hFb using fun j : Fin m =>
        ih (tt j) (fun o => D (θ j) * Gc (b j) o * (D (θ j))ᴴ) (D (θ j) * wk p (b j) * K)
          (povm_conj _ _ (D_unitary _ (hθ j)) (hGc (b j))) (ε / 4) (by linarith)
      refine ⟨_, hlaw Fm hFm, fun o => ?_⟩
      have t1 : ∀ j (G : M2), (D (θ j) * wk p (b j))ᴴ * (D (θ j) * G * (D (θ j))ᴴ) * (D (θ j) * wk p (b j)) =
          (wk p (b j))ᴴ * G * wk p (b j) := fun j G => by
        have h := D_unitary (θ j) (hθ j)
        have hD : ∀ X : M2, (D (θ j))ᴴ * (D (θ j) * X) = X := fun X => by
          rw [← Matrix.mul_assoc, h, Matrix.one_mul]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD]
      have hEo : E o = ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * (D (θ j) * Gc (b j) o * (D (θ j))ᴴ) *
          (D (θ j) * wk p (b j))) := by
        simp only [t1]
        rw [bool_split w b (fun c => (wk p c)ᴴ * Gc c o * wk p c), hs1, hs2]
        simp only [Complex.ofReal_one, one_smul, Gc, if_true, Bool.false_eq_true, if_false]
        exact hEq o
      have hdiff : Kᴴ * (E o - ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * Fm j o * (D (θ j) * wk p (b j)))) * K =
          ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j) * K)ᴴ * (D (θ j) * Gc (b j) o * (D (θ j))ᴴ - Fm j o) *
            (D (θ j) * wk p (b j) * K)) := by
        rw [hEo, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← smul_sub, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hwsum : ∑ j, w j = 2 := by
        have : ∑ j, w j = (∑ j, if b j then w j else 0) + (∑ j, if b j then 0 else w j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          cases b j <;> simp
        rw [this, hs1, hs2]; norm_num
      have hdet : ∀ j, ‖WeakSplit.det2 (D (θ j) * wk p (b j) * K)‖ =
          Real.sqrt p * Real.sqrt (1 - p) * ‖WeakSplit.det2 K‖ := fun j => by
        rw [WeakSplit.det2_mul, WeakSplit.det2_mul, norm_mul, norm_mul, norm_det2_D _ (hθ j), norm_det2_wk, one_mul]
      show Small _ (Kᴴ * (E o - ∑ j, ((w j : ℝ) : ℂ) • ((D (θ j) * wk p (b j))ᴴ * Fm j o * (D (θ j) * wk p (b j)))) * K)
      rw [hdiff]
      have hs := small_finsum Finset.univ
        (fun j => w j * (4 * ‖WeakSplit.det2 (D (θ j) * wk p (b j) * K)‖ * lam ^ n + ε / 4)) _
        (fun j _ => small_smul (w j) (hw0 j) (hFb j o))
      refine small_mono hs (le_of_eq ?_)
      simp only [hdet]
      rw [← Finset.sum_mul, hwsum, hlam, pow_succ]
      ring
    obtain ⟨F, hF, hFb⟩ := rotation_by_retry L T Rd (fun K => 4 * ‖WeakSplit.det2 K‖ * lam ^ (n + 1) + ε / 2) C
      hT hRd hready he hC hfin hcrude s E K hE (ε / 2) (by linarith)
    exact ⟨F, hF, fun o => small_mono (hFb o) (by linarith)⟩

/-- M3, the core, over the tuple laws alone. A family meeting the tuple laws, with a weak reading of a strength
from a third to two thirds other than a half, holds every POVM at every situation. -/
theorem tuple_laws_and_a_weak_reading_hold_every_POVM {S : Type} {k : ℕ} {B : S → Set (Fin k → M2)}
    (L : TupLaws B) (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p ≤ 2 / 3) (hne : p ≠ 1 / 2) (hW : HasWeak B p)
    (s : S) (E : Fin k → M2) (hE : ∀ o, PCf (E o)) (hS : ∑ o, E o = 1) : E ∈ B s := by
  obtain ⟨q, hq, hq2, hWq⟩ : ∃ q, 1 / 3 ≤ q ∧ q < 1 / 2 ∧ HasWeak B q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, hp, h, hW⟩
    · exact ⟨1 - p, by linarith, by linarith, hasWeak_flip p hW⟩
  have hH : ∀ o, (E o)ᴴ = E o := fun o => herm_of_PCf (E o) (hE o)
  have hP : ∀ o x, 0 ≤ (form (E o) x).re := fun o x => ((hE o) x).2.1
  have hlam1 : 2 * Real.sqrt q * Real.sqrt (1 - q) < 1 := by
    have h1 : (2 * Real.sqrt q * Real.sqrt (1 - q)) ^ 2 = 4 * (q * (1 - q)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have h2 : 4 * (q * (1 - q)) < 1 := by nlinarith [sq_pos_of_ne_zero (show (1 - 2 * q) ≠ 0 by
      intro e; linarith)]
    have h0 : 0 ≤ 2 * Real.sqrt q * Real.sqrt (1 - q) := by positivity
    nlinarith
  apply L.closed s E
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 8 by linarith) hlam1
  obtain ⟨F, hF, hb⟩ := core_bound2 L q hq hq2 hWq n s E 1 ⟨hH, hP, hS⟩ (δ / 2) (by linarith)
  have hdet1 : ‖WeakSplit.det2 1‖ = 1 := by simp [WeakSplit.det2]
  refine ⟨F, hF, fun o => ?_⟩
  have h1 := hb o
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, hdet1, mul_one] at h1
  exact small_mono (small_sub_comm h1) (by linarith)

end APFOne.Core
