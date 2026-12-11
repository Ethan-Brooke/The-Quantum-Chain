/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_steering_limit_whose_misses_turn_by_any_unitary_a_turn_instrument_at_each_situation_a_sign_on_success_every_positive_contraction_is_near_members_of_any_family_meeting_the_laws
title: The steering limit with misses that turn by any unitary. For any family of sets of effects that meets the step
 laws (a turn instrument at each situation with a turn that never comes back, a reading along a direction of the
 second axis with its continuations, and a quarter-turn instrument whose successes turn by D(alpha) Q D(plus or minus
 one) and whose misses turn by any unitary), every positive contraction is near members at every situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 11:38 Pacific: "Good proceed". The builder's NOTE of 11:16 and MSG_231;
 this seat's MSG_232. Thm_APFSib_the_steering_limit_redrawn… (row 142, 37498dfe…), carried with the miss hypothesis
 read as unitarity in place of a turn about the third axis: D_unitary _ (hγ j) becomes hγ j, D (γ j) becomes W j,
 and the namespace moves to APFSib.Steering3. No other line of any proof changes. The redrawn file stays, read back.
status: Theorems about two by two complex matrices and the laws as hypotheses. No world is named.
statement: in words. As row 142, items 1 to 6, under the laws of the definition file named in the import: the coins at
 one situation's turn instrument; every multiple of one between nought and one, every turn about the third axis of
 a member, and every reading along the second axis in every set; the balance of a quarter turn for either sign;
 under the laws, every matrix real in the form between nought and the vector's size, and so every positive
 contraction, in every set (retry_signs, effects_in_every_set, contractions_in_every_set); the approached sets of a
 family meeting the step laws meet the laws (approached_laws); so for any family meeting the step laws, every
 positive contraction is nearer than epsilon to a member of every set (every_positive_contraction_near_a_member).
 7. (stepLaws_of_redrawn) Every family meeting row 142's step laws meets these.
note: The quarter word's misses after the mark on opposite sides, X D(gamma), and after the mark on the same side,
 D(gamma), are both unitary, so both are allowed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitWhoseMissesTurnByAnyUnitaryATurnInstrumentAtEachSituationASignOnSuccessAReadingWithItsContinuationsAndTheApproachedSets
import Definitions.Def_APFSib_TheSteeringLimitRedrawnATurnInstrumentAtEachSituationASignOnSuccessAReadingWithItsContinuationsAndTheApproachedSets
import Theorems.Thm_APFSib_the_steering_limit_from_a_turn_that_never_comes_back_a_reading_along_the_second_axis_and_a_balanced_quarter_turn_every_positive_contraction_is_approached

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFSib.Steering3

/-! ## 1. One situation's turn instrument -/

section Turn

variable {S : Type} {A : S → Set M2} {s : S} (T : TurnAt A s)
include T

theorem t_sum_ite (a b : ℝ) :
    ∑ j, T.w j * (if j = T.j0 then a else b) = T.w T.j0 * a + (1 - T.w T.j0) * b := by
  have h : ∀ j, T.w j * (if j = T.j0 then a else b) = T.w j * b + (if j = T.j0 then T.w j * (a - b) else 0) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, ← Finset.sum_mul, T.w_sum,
    Finset.sum_ite_eq' Finset.univ T.j0 (fun j => T.w j * (a - b))]
  simp only [Finset.mem_univ, if_true]; ring

theorem t_w0_le_one : T.w T.j0 ≤ 1 := T.w0_lt.le

theorem t_coin_mix (a b : ℝ) (ha : ((a : ℝ) : ℂ) • (1 : M2) ∈ A s) (hb : ((b : ℝ) : ℂ) • (1 : M2) ∈ A s) :
    ((T.w T.j0 * a + (1 - T.w T.j0) * b : ℝ) : ℂ) • (1 : M2) ∈ A s := by
  have h := T.turn (fun j => ((if j = T.j0 then a else b : ℝ) : ℂ) • (1 : M2))
    (fun j => by split_ifs; exacts [ha, hb])
  have e : (∑ j, ((T.w j : ℝ) : ℂ) • ((D (T.u j))ᴴ * (((if j = T.j0 then a else b : ℝ) : ℂ) • (1 : M2)) *
      D (T.u j))) = ((T.w T.j0 * a + (1 - T.w T.j0) * b : ℝ) : ℂ) • (1 : M2) := by
    simp_rw [conj_scalar _ (T.u_unit _), smul_smul]
    rw [← Finset.sum_smul, ← t_sum_ite T a b]
    push_cast; rfl
  rwa [e] at h

theorem t_coin_approx (h0 : (0 : M2) ∈ A s) (h1 : (1 : M2) ∈ A s) : ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    ∃ c : ℝ, ((c : ℝ) : ℂ) • (1 : M2) ∈ A s ∧ |x - c| ≤ (max (T.w T.j0) (1 - T.w T.j0)) ^ N := by
  have hw0 := T.w0_pos; have hw1 := T.w0_lt
  intro N
  induction N with
  | zero =>
    intro x hx0 hx1
    refine ⟨0, by simpa using h0, ?_⟩
    rw [pow_zero, sub_zero, abs_of_nonneg hx0]; exact hx1
  | succ N ih =>
    intro x hx0 hx1
    have hρ0 : T.w T.j0 ≤ max (T.w T.j0) (1 - T.w T.j0) := le_max_left _ _
    have hρ1 : 1 - T.w T.j0 ≤ max (T.w T.j0) (1 - T.w T.j0) := le_max_right _ _
    have hpow : 0 ≤ (max (T.w T.j0) (1 - T.w T.j0)) ^ N := pow_nonneg (le_trans hw0.le hρ0) N
    rcases le_or_gt x (T.w T.j0) with hx | hx
    · obtain ⟨c, hc, hcx⟩ := ih (x / T.w T.j0) (div_nonneg hx0 hw0.le) ((div_le_one hw0).mpr hx)
      refine ⟨T.w T.j0 * c + (1 - T.w T.j0) * 0, t_coin_mix T c 0 hc (by simpa using h0), ?_⟩
      have : x - (T.w T.j0 * c + (1 - T.w T.j0) * 0) = T.w T.j0 * (x / T.w T.j0 - c) := by
        field_simp; ring
      rw [this, abs_mul, abs_of_pos hw0, pow_succ]
      calc T.w T.j0 * |x / T.w T.j0 - c| ≤ T.w T.j0 * (max (T.w T.j0) (1 - T.w T.j0)) ^ N :=
            mul_le_mul_of_nonneg_left hcx hw0.le
        _ ≤ (max (T.w T.j0) (1 - T.w T.j0)) ^ N * max (T.w T.j0) (1 - T.w T.j0) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hρ0 hpow
    · have h1w : 0 < 1 - T.w T.j0 := by linarith
      obtain ⟨c, hc, hcx⟩ := ih ((x - T.w T.j0) / (1 - T.w T.j0)) (div_nonneg (by linarith) h1w.le)
        ((div_le_one h1w).mpr (by linarith))
      refine ⟨T.w T.j0 * 1 + (1 - T.w T.j0) * c, t_coin_mix T 1 c (by simpa using h1) hc, ?_⟩
      have : x - (T.w T.j0 * 1 + (1 - T.w T.j0) * c) = (1 - T.w T.j0) * ((x - T.w T.j0) / (1 - T.w T.j0) - c) := by
        field_simp; ring
      rw [this, abs_mul, abs_of_pos h1w, pow_succ]
      calc (1 - T.w T.j0) * |(x - T.w T.j0) / (1 - T.w T.j0) - c| ≤ (1 - T.w T.j0) * (max (T.w T.j0) (1 - T.w T.j0)) ^ N :=
            mul_le_mul_of_nonneg_left hcx h1w.le
        _ ≤ (max (T.w T.j0) (1 - T.w T.j0)) ^ N * max (T.w T.j0) (1 - T.w T.j0) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hρ1 hpow

theorem t_attempt (X : M2) (β : ℝ)
    (hfall : ∀ r : ℂ, ‖r‖ = 1 → ∃ F ∈ A s, Small β (F - (D r)ᴴ * X * D r)) :
    ∀ (k : ℕ) (δg : ℝ) (r : ℂ), ‖r‖ = 1 →
      (∃ F ∈ A s, Small δg (F - (D (r * star (T.u T.j0) ^ k))ᴴ * X * D (r * star (T.u T.j0) ^ k))) →
      ∃ F ∈ A s, Small (T.w T.j0 ^ k * δg + (1 - T.w T.j0 ^ k) * β) (F - (D r)ᴴ * X * D r) := by
  intro k
  induction k with
  | zero =>
    intro δg r _ hgood
    simpa using hgood
  | succ k ih =>
    intro δg r hr hgood
    have hu0 := T.u_unit T.j0
    have hr' : ‖r * star (T.u T.j0)‖ = 1 := norm_mul_unit _ _ hr (norm_star_unit _ hu0)
    have hgood' : ∃ F ∈ A s, Small δg (F - (D (r * star (T.u T.j0) * star (T.u T.j0) ^ k))ᴴ * X *
        D (r * star (T.u T.j0) * star (T.u T.j0) ^ k)) := by
      have e : r * star (T.u T.j0) * star (T.u T.j0) ^ k = r * star (T.u T.j0) ^ (k + 1) := by ring
      rw [e]; exact hgood
    have h0 := ih δg (r * star (T.u T.j0)) hr' hgood'
    set e0 := T.w T.j0 ^ k * δg + (1 - T.w T.j0 ^ k) * β with he0
    have hex : ∀ j, ∃ F ∈ A s, Small (if j = T.j0 then e0 else β)
        (F - (D (r * star (T.u j)))ᴴ * X * D (r * star (T.u j))) := by
      intro j
      split_ifs with hj
      · subst hj; exact h0
      · exact hfall _ (norm_mul_unit _ _ hr (norm_star_unit _ (T.u_unit j)))
    choose F hFA hFs using hex
    refine ⟨_, T.turn F hFA, ?_⟩
    have ediff : (∑ j, ((T.w j : ℝ) : ℂ) • ((D (T.u j))ᴴ * F j * D (T.u j))) - (D r)ᴴ * X * D r =
        ∑ j, ((T.w j : ℝ) : ℂ) • ((D (T.u j))ᴴ * (F j - (D (r * star (T.u j)))ᴴ * X * D (r * star (T.u j))) *
          D (T.u j)) := by
      have hs : ∀ j, (D (T.u j))ᴴ * (F j - (D (r * star (T.u j)))ᴴ * X * D (r * star (T.u j))) * D (T.u j) =
          (D (T.u j))ᴴ * F j * D (T.u j) - (D r)ᴴ * X * D r := by
        intro j
        rw [Matrix.mul_sub, Matrix.sub_mul, ← G_shift X (T.u j) r (T.u_unit j)]
      simp_rw [hs, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hw : (∑ j, ((T.w j : ℝ) : ℂ)) = 1 := by exact_mod_cast T.w_sum
      rw [hw, one_smul]
    rw [ediff]
    have hsm := small_finsum Finset.univ (fun j => T.w j * (if j = T.j0 then e0 else β)) _
      (fun j _ => small_smul (T.w j) (T.w_nonneg j) (small_conj (D (T.u j)) (D_unitary _ (T.u_unit j)) (hFs j)))
    refine small_mono hsm (le_of_eq ?_)
    rw [t_sum_ite T e0 β, he0]; ring

end Turn

/-! ## 2. Under the laws: coins, turns about the third axis, readings -/

section Laws

variable {S : Type} {A : S → Set M2} (L : Laws A)
include L

/-- The coins give every multiple of one between nought and one, in every set. -/
theorem coin_every (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ s, ((x : ℝ) : ℂ) • (1 : M2) ∈ A s := by
  intro s
  have T := L.turnAt s
  apply L.closed
  intro δ hδ
  have hρ : max (T.w T.j0) (1 - T.w T.j0) < 1 := max_lt T.w0_lt (by linarith [T.w0_pos])
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hρ
  obtain ⟨c, hc, hcx⟩ := t_coin_approx T (L.zero_mem s) (L.one_mem s) N x hx0 hx1
  refine ⟨((c : ℝ) : ℂ) • (1 : M2), hc, ?_⟩
  have e : ((c : ℝ) : ℂ) • (1 : M2) - ((x : ℝ) : ℂ) • (1 : M2) = ((c - x : ℝ) : ℂ) • (1 : M2) := by
    rw [← sub_smul]; push_cast; rfl
  rw [e]
  exact small_scalar _ _ (by rw [abs_sub_comm]; linarith)

/-- Every set is closed under every turn about the third axis. -/
theorem turn_closed (s : S) (X : M2) (hX : X ∈ A s) (r : ℂ) (hr : ‖r‖ = 1) : (D r)ᴴ * X * D r ∈ A s := by
  have T := L.turnAt s
  apply L.closed
  intro δ hδ
  have hu0 := T.u_unit T.j0
  have hw0 := T.w0_pos
  obtain ⟨K, hK⟩ := uniform_powers (T.u T.j0) hu0 (T.u0_free) (δ / 4) (by linarith)
  set c := T.w T.j0 ^ K with hc
  have hc0 : 0 < c := pow_pos hw0 K
  have hc1 : c ≤ 1 := pow_le_one₀ hw0.le (t_w0_le_one T)
  have hXs := L.bnd s X hX
  have retry : ∀ m : ℕ, ∀ r' : ℂ, ‖r'‖ = 1 →
      ∃ F ∈ A s, Small (2 * (δ / 4) + (1 - c) ^ m) (F - (D r')ᴴ * X * D r') := by
    intro m
    induction m with
    | zero =>
      intro r' hr'
      refine ⟨0, L.zero_mem s, ?_⟩
      rw [zero_sub]
      exact small_mono (small_neg (small_conj _ (D_unitary r' hr') hXs)) (by rw [pow_zero]; linarith)
    | succ m ih =>
      intro r' hr'
      obtain ⟨k, hkK, hk⟩ := hK r' hr'
      have hq : ‖r' * star (T.u T.j0) ^ k‖ = 1 := by
        rw [norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one, hr']
      have hq1 : ‖r' * star (T.u T.j0) ^ k - 1‖ = ‖r' - T.u T.j0 ^ k‖ := by
        have : r' * star (T.u T.j0) ^ k - 1 = (r' - T.u T.j0 ^ k) * star (T.u T.j0) ^ k := by
          have h1 : T.u T.j0 ^ k * star (T.u T.j0) ^ k = 1 := by
            rw [← mul_pow, mul_comm, star_mul_self_unit _ hu0, one_pow]
          linear_combination (1 : ℂ) * h1
        rw [this, norm_mul, norm_pow, norm_star, hu0, one_pow, mul_one]
      have hgood : ∃ F ∈ A s, Small (2 * (δ / 4))
          (F - (D (r' * star (T.u T.j0) ^ k))ᴴ * X * D (r' * star (T.u T.j0) ^ k)) := by
        refine ⟨X, hX, small_sub_comm (small_mono (G_near X hXs _ hq) ?_)⟩
        rw [hq1]; linarith
      obtain ⟨F, hF, hFs⟩ := t_attempt T X _ ih k _ r' hr' hgood
      refine ⟨F, hF, small_mono hFs ?_⟩
      have hwk : c ≤ T.w T.j0 ^ k := pow_le_pow_of_le_one hw0.le (t_w0_le_one T) hkK
      have hwk1 : T.w T.j0 ^ k ≤ 1 := pow_le_one₀ hw0.le (t_w0_le_one T)
      have hpm : 0 ≤ (1 - c) ^ m := pow_nonneg (by linarith) m
      rw [pow_succ]
      nlinarith
  have hlt : 1 - c < 1 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith) (show 1 - c < 1 from hlt)
  obtain ⟨F, hF, hFs⟩ := retry m r hr
  exact ⟨F, hF, small_mono hFs (by linarith)⟩


/-- Every reading along the second axis, turned to any direction, with weights between nought and one. -/
theorem reading_every (s : S) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (v : ℂ)
    (hv : ‖v‖ = 1) : ((a : ℝ) : ℂ) • Py v + ((b : ℝ) : ℂ) • Py (-v) ∈ A s := by
  obtain ⟨v0, k, wR, pos, x, t, hv0, -, hx, hp, hn, hR⟩ := L.read s
  have hcoin : ∀ j, (if pos j then ((a : ℝ) : ℂ) • (1 : M2) else ((b : ℝ) : ℂ) • (1 : M2)) ∈ A (t j) := by
    intro j; split_ifs
    · exact coin_every L a ha0 ha1 (t j)
    · exact coin_every L b hb0 hb1 (t j)
  have h := hR _ hcoin
  have hform : ∀ (c : ℝ) j, (form (((c : ℝ) : ℂ) • (1 : M2)) (x j)).re = c := by
    intro c j
    rw [form_smul, form_one, ← Complex.ofReal_mul, Complex.ofReal_re, hx j, mul_one]
  have hterm : ∀ j, ((wR j * (form (if pos j then ((a : ℝ) : ℂ) • (1 : M2) else ((b : ℝ) : ℂ) • (1 : M2))
      (x j)).re : ℝ) : ℂ) • Py (if pos j then v0 else -v0) =
      (((if pos j then wR j else 0) * a : ℝ) : ℂ) • Py v0 + (((if pos j then 0 else wR j) * b : ℝ) : ℂ) • Py (-v0) := by
    intro j
    cases hpj : pos j <;> simp only [↓reduceIte, Bool.false_eq_true, hform] <;> simp
  have e : (∑ j, ((wR j * (form (if pos j then ((a : ℝ) : ℂ) • (1 : M2) else ((b : ℝ) : ℂ) • (1 : M2))
      (x j)).re : ℝ) : ℂ) • Py (if pos j then v0 else -v0)) = ((a : ℝ) : ℂ) • Py v0 + ((b : ℝ) : ℂ) • Py (-v0) := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.sum_mul, hp, hn, one_mul, one_mul]
  rw [e] at h
  have hr : ‖v * star v0‖ = 1 := norm_mul_unit _ _ hv (norm_star_unit _ hv0)
  have h2 := turn_closed L s _ h _ hr
  have e1 : v0 * (v * star v0) = v := by
    rw [mul_comm v, ← mul_assoc, mul_comm v0, star_mul_self_unit _ hv0, one_mul]
  have e2 : (D (v * star v0))ᴴ * (((a : ℝ) : ℂ) • Py v0 + ((b : ℝ) : ℂ) • Py (-v0)) * D (v * star v0) =
      ((a : ℝ) : ℂ) • Py v + ((b : ℝ) : ℂ) • Py (-v) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Py_conj _ _ hr, Py_conj _ _ hr, e1, neg_mul, e1]
  rwa [e2] at h2

end Laws

/-! ## 3. A balanced quarter turn and one turn about the third axis, for either sign -/

theorem balance_at (Q : M2) (hQ : Qᴴ * Q = 1) (h00 : Complex.normSq (Q 0 0) = 1 / 2)
    (h01 : Complex.normSq (Q 0 1) = 1 / 2) (E : M2) (hE : PCf E) (b : ℂ) (hb : ‖b‖ = 1)
    (hT : Q 0 0 * star (Q 0 1) * E 0 1 * star b + star (Q 0 0 * star (Q 0 1) * E 0 1 * star b) = 0) :
    ∃ (a c : ℝ) (v : ℂ), 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ ‖v‖ = 1 ∧
      Q * (D b * E * (D b)ᴴ) * Qᴴ = ((a : ℝ) : ℂ) • Py v + ((c : ℝ) : ℂ) • Py (-v) := by
  obtain ⟨hE10, _, _⟩ := herm_of_form_real (fun x => (hE x).1)
  have hQe : ∀ i j, (Qᴴ * Q) i j = (1 : M2) i j := fun i j => by rw [hQ]
  have q00 := hQe 0 0; have q01 := hQe 0 1; have q11 := hQe 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at q00 q01 q11
  have c00 : star (Q 0 0) * Q 0 0 = (1 / 2 : ℂ) := by
    have := Complex.normSq_eq_conj_mul_self (z := Q 0 0); rw [h00] at this
    rw [Complex.star_def, ← this]; push_cast; ring
  have c01 : star (Q 0 1) * Q 0 1 = (1 / 2 : ℂ) := by
    have := Complex.normSq_eq_conj_mul_self (z := Q 0 1); rw [h01] at this
    rw [Complex.star_def, ← this]; push_cast; ring
  have c10 : star (Q 1 0) * Q 1 0 = (1 / 2 : ℂ) := by linear_combination q00 - c00
  have c11 : star (Q 1 1) * Q 1 1 = (1 / 2 : ℂ) := by linear_combination q11 - c01
  set κ := Q 0 0 * star (Q 0 1) * E 0 1 with hκ
  have hbb : star b * b = 1 := star_mul_self_unit b hb
  set G := Q * (D b * E * (D b)ᴴ) * Qᴴ with hG
  have hPG : PCf G := by
    have h1 := PCf_conj (PCf_conj hE (D b)ᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact D_unitary' b hb)) Qᴴ
      (conjTranspose_unitary Q hQ)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
    rw [hG]; exact h1
  obtain ⟨hG10, hG00, hG11⟩ := herm_of_form_real (fun x => (hPG x).1)
  have hdiag : G 0 0 = G 1 1 := by
    have e00 : G 0 0 = Q 0 0 * E 0 0 * star (Q 0 0) + Q 0 0 * (E 0 1 * star b) * star (Q 0 1) +
        Q 0 1 * (b * E 1 0) * star (Q 0 0) + Q 0 1 * (b * E 1 1 * star b) * star (Q 0 1) := by
      rw [hG]; simp [Matrix.mul_apply, Fin.sum_univ_two, D, Matrix.conjTranspose_apply, Matrix.vecMul,
        dotProduct]; ring
    have e11 : G 1 1 = Q 1 0 * E 0 0 * star (Q 1 0) + Q 1 0 * (E 0 1 * star b) * star (Q 1 1) +
        Q 1 1 * (b * E 1 0) * star (Q 1 0) + Q 1 1 * (b * E 1 1 * star b) * star (Q 1 1) := by
      rw [hG]; simp [Matrix.mul_apply, Fin.sum_univ_two, D, Matrix.conjTranspose_apply, Matrix.vecMul,
        dotProduct]; ring
    rw [e00, e11, hE10]
    have hq' : Q 0 0 * star (Q 0 1) + Q 1 0 * star (Q 1 1) = 0 := by
      have := congrArg star q01; simp only [star_add, star_mul', star_star, star_zero] at this
      linear_combination this
    have hT' : κ * star b + star (κ * star b) = 0 := hT
    simp only [hκ, star_mul', star_star] at hT'
    linear_combination (E 0 0) * (c00 - c10) + (b * E 1 1 * star b) * (c01 - c11) -
      (E 0 1 * star b) * hq' - (b * star (E 0 1)) * q01 + 2 * hT'
  set t := (G 0 0).re with ht
  have hGt : G 0 0 = (t : ℂ) := Complex.ext rfl (by simp [hG00])
  have hGt' : G 1 1 = (t : ℂ) := by rw [← hdiag, hGt]
  set z := G 0 1 with hz
  have hf : ∀ w : ℂ, form G ![1, w] = (t : ℂ) + z * w + star w * star z + star w * t * w := by
    intro w; rw [form_one_c, hGt, hGt', hG10]
  by_cases hz0 : z = 0
  · have h1 := hPG ![1, 0]
    have hn : nsq ![1, 0] = 1 := by simp [nsq, Fin.sum_univ_two]
    have hf0 : form G ![1, 0] = (t : ℂ) := by rw [hf 0]; simp
    rw [hf0, hn, Complex.ofReal_re] at h1
    obtain ⟨_, h1a, h1b⟩ := h1
    refine ⟨t, t, 1, h1a, h1b, h1a, h1b, by simp, ?_⟩
    show G = _
    refine m2_ext ?_ ?_ ?_ ?_
    · rw [hGt]; simp [Py]; ring
    · show z = _; rw [hz0]; simp [Py]; ring
    · rw [hG10, hz0]; simp [Py]; ring
    · rw [hGt']; simp [Py]; ring
  · have hzn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hzc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    set w := star z / ((‖z‖ : ℝ) : ℂ) with hw
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hzn]
    have hwn' : ‖-w‖ = 1 := by rw [norm_neg, hwn]
    have hsw : star w * w = 1 := star_mul_self_unit w hwn
    have hzw : z * w = ((‖z‖ : ℝ) : ℂ) := by
      rw [hw, mul_div_assoc', hzz]; field_simp; push_cast; ring
    have hp := hPG ![1, w]; have hm := hPG ![1, -w]
    rw [nsq_one_unit _ hwn] at hp; rw [nsq_one_unit _ hwn'] at hm
    have fp : form G ![1, w] = ((2 * t + 2 * ‖z‖ : ℝ) : ℂ) := by
      rw [hf]
      have : star w * star z = star (z * w) := by rw [star_mul']; ring
      rw [this, hzw, show star w * (t : ℂ) * w = (t : ℂ) * (star w * w) by ring, hsw]
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have fm : form G ![1, -w] = ((2 * t - 2 * ‖z‖ : ℝ) : ℂ) := by
      rw [hf]
      have : star (-w) * star z = -star (z * w) := by rw [star_neg, star_mul']; ring
      rw [this, mul_neg, hzw, show star (-w) * (t : ℂ) * -w = (t : ℂ) * (star w * w) by rw [star_neg]; ring, hsw]
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [fp, Complex.ofReal_re] at hp
    rw [fm, Complex.ofReal_re] at hm
    refine ⟨t + ‖z‖, t - ‖z‖, z / ((‖z‖ : ℝ) : ℂ), by linarith [hp.2.1], by linarith [hp.2.2],
      by linarith [hm.2.1], by linarith [hm.2.2], ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hzn]
    · show G = _
      refine m2_ext ?_ ?_ ?_ ?_
      · rw [hGt]; simp [Py]; ring
      · show z = _; simp [Py]; field_simp; ring
      · rw [hG10]; simp [Py, Complex.conj_ofReal]; field_simp; ring
      · rw [hGt']; simp [Py]; ring


theorem balance_signs (Q : M2) (hQ : Qᴴ * Q = 1) (h00 : Complex.normSq (Q 0 0) = 1 / 2)
    (h01 : Complex.normSq (Q 0 1) = 1 / 2) (E : M2) (hE : PCf E) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ β : ℂ, (β = 1 ∨ β = -1) → ∃ (a c : ℝ) (v : ℂ), 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      ‖v‖ = 1 ∧ Q * (D (β * b) * E * (D (β * b))ᴴ) * Qᴴ = ((a : ℝ) : ℂ) • Py v + ((c : ℝ) : ℂ) • Py (-v) := by
  set κ := Q 0 0 * star (Q 0 1) * E 0 1 with hκ
  obtain ⟨b, hb, hT⟩ : ∃ b : ℂ, ‖b‖ = 1 ∧ κ * star b + star (κ * star b) = 0 := by
    by_cases hk : κ = 0
    · exact ⟨1, by simp, by rw [hk]; simp⟩
    · have hkn : (‖κ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hk
      refine ⟨Complex.I * κ / ‖κ‖, ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hk)]
      · have e1 : κ * star (Complex.I * κ / ((‖κ‖ : ℝ) : ℂ)) = -Complex.I * ((‖κ‖ : ℝ) : ℂ) := by
          rw [star_div₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
          rw [show κ * (-Complex.I * (starRingEnd ℂ) κ / ((‖κ‖ : ℝ) : ℂ)) =
            -Complex.I * (κ * (starRingEnd ℂ) κ) / ((‖κ‖ : ℝ) : ℂ) by ring]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; field_simp; push_cast; ring
        rw [e1, star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  refine ⟨b, hb, fun β hβ => balance_at Q hQ h00 h01 E hE (β * b) ?_ ?_⟩
  · rcases hβ with rfl | rfl <;> simp [hb]
  · rcases hβ with rfl | rfl
    · simpa [hκ] using hT
    · have e : κ * star (-1 * b) + star (κ * star (-1 * b)) = -(κ * star b + star (κ * star b)) := by
        simp only [neg_one_mul, star_neg, mul_neg, neg_add]
      rw [e, hT, neg_zero]

theorem sign_unit (β : ℂ) (h : β = 1 ∨ β = -1) : ‖β‖ = 1 := by
  rcases h with rfl | rfl <;> simp

theorem unit_sandwich_sign (Y Q W X : M2) (hY : Yᴴ * Y = 1) (hQ : Qᴴ * Q = 1) (hW : Wᴴ * W = 1) :
    (Y * Q * W)ᴴ * (Y * (Q * (W * X * Wᴴ) * Qᴴ) * Yᴴ) * (Y * Q * W) = X := by
  calc (Y * Q * W)ᴴ * (Y * (Q * (W * X * Wᴴ) * Qᴴ) * Yᴴ) * (Y * Q * W)
      = Wᴴ * ((Y * Q)ᴴ * (Y * (Q * (W * X * Wᴴ) * Qᴴ) * Yᴴ) * (Y * Q)) * W := by
        rw [Matrix.conjTranspose_mul (Y * Q) W]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * (W * X * Wᴴ) * W := by rw [unit_sandwich Y Q _ hY hQ]
    _ = X := unit_back W X hW

/-! ## 4. Every positive contraction is in every set -/

theorem q_le_one_step {S : Type} {A : S → Set M2} (L : StepLaws A) (s : S) : L.q ≤ 1 := by
  obtain ⟨Q, -, -, -, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, -, -, -, -⟩ := L.quarter s
  have : 0 ≤ ∑ j, wM j := Finset.sum_nonneg (fun j _ => hwM j)
  linarith

section Laws2

variable {S : Type} {A : S → Set M2} (L : Laws A)
include L

/-- With m tries of the quarter-turn instrument, every matrix real in the form, between nought and the vector's
size, is nearer than the m-th power of one less the least chance of success, in every set. -/
theorem retry_signs (m : ℕ) : ∀ (E : M2), PCf E → ∀ s, ∃ F ∈ A s, Small ((1 - L.q) ^ m) (F - E) := by
  induction m with
  | zero =>
    intro E hE s
    refine ⟨0, L.zero_mem s, ?_⟩
    rw [pow_zero, zero_sub]; exact small_neg (small_of_PCf hE)
  | succ m ih =>
    intro E hE s
    obtain ⟨Q, hQ, h00, h01, m₁, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hcomb⟩ := L.quarter s
    obtain ⟨b, hb, hbal⟩ := balance_signs Q hQ h00 h01 E hE
    have hE1P : PCf (D b * E * (D b)ᴴ) := by
      have := PCf_conj hE (D b)ᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact D_unitary' b hb)
      rwa [Matrix.conjTranspose_conjTranspose] at this
    choose a c v ha0 ha1 hc0 hc1 hv hR using fun j => hbal (β j) (hβ j)
    have hRA : ∀ j t, ((a j : ℝ) : ℂ) • Py (v j) + ((c j : ℝ) : ℂ) • Py (-(v j)) ∈ A t :=
      fun j t => reading_every L t (a j) (c j) (ha0 j) (ha1 j) (hc0 j) (hc1 j) (v j) (hv j)
    set E1 := D b * E * (D b)ᴴ with hE1
    let FS : Fin m₁ → M2 := fun j =>
      (D (star (α j)))ᴴ * (((a j : ℝ) : ℂ) • Py (v j) + ((c j : ℝ) : ℂ) • Py (-(v j))) * D (star (α j))
    have hFSA : ∀ j, FS j ∈ A (sS j) := fun j => turn_closed L _ _ (hRA j _) _ (norm_star_unit _ (hα j))
    have hFSe : ∀ j, (D (α j) * Q * D (β j))ᴴ * FS j * (D (α j) * Q * D (β j)) = E1 := by
      intro j
      show (D (α j) * Q * D (β j))ᴴ * ((D (star (α j)))ᴴ * (((a j : ℝ) : ℂ) • Py (v j) +
        ((c j : ℝ) : ℂ) • Py (-(v j))) * D (star (α j))) * (D (α j) * Q * D (β j)) = E1
      have hDb : D (β j * b) * E * (D (β j * b))ᴴ = D (β j) * E1 * (D (β j))ᴴ := by
        rw [hE1, ← D_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [D_ct (star (α j)), star_star, ← D_ct, ← hR j, hDb]
      exact unit_sandwich_sign _ _ _ _ (D_unitary _ (hα j)) hQ (D_unitary _ (sign_unit _ (hβ j)))
    have hMP : ∀ j, PCf ((Wm j)ᴴᴴ * E1 * (Wm j)ᴴ) :=
      fun j => PCf_conj hE1P _ (conjTranspose_unitary _ (hγ j))
    choose FM hFMA hFMs using fun j => ih _ (hMP j) (sM j)
    have hFcA := hcomb FS FM hFSA hFMA
    set Fc := ∑ j, ((wS j : ℝ) : ℂ) • ((D (α j) * Q * D (β j))ᴴ * FS j * (D (α j) * Q * D (β j))) +
      ∑ j, ((wM j : ℝ) : ℂ) • ((Wm j)ᴴ * FM j * Wm j) with hFc
    have hX : ∀ j, (Wm j)ᴴ * (FM j - (Wm j)ᴴᴴ * E1 * (Wm j)ᴴ) * Wm j =
        (Wm j)ᴴ * FM j * Wm j - E1 := by
      intro j
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
        unit_back _ _ (hγ j)]
    have hdiff : Fc - E1 = ∑ j, ((wM j : ℝ) : ℂ) •
        ((Wm j)ᴴ * (FM j - (Wm j)ᴴᴴ * E1 * (Wm j)ᴴ) * Wm j) := by
      simp_rw [hX, smul_sub, Finset.sum_sub_distrib]
      rw [hFc]
      simp_rw [hFSe]
      rw [← Finset.sum_smul, ← Finset.sum_smul]
      have hc : ∑ j, ((wS j : ℝ) : ℂ) = 1 - ∑ j, ((wM j : ℝ) : ℂ) := by
        have h' : ∑ j, wS j = 1 - ∑ j, wM j := by linarith
        rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, h']; push_cast; ring
      rw [hc, sub_smul, one_smul]; abel
    have hsmall : Small (∑ j, wM j * (1 - L.q) ^ m) (Fc - E1) := by
      rw [hdiff]
      exact small_finsum _ _ _ (fun j _ => small_smul (wM j) (hwM j)
        (small_conj (Wm j) (hγ j) (hFMs j)))
    have hq1 := q_le_one_step L.toStepLaws s
    have hbound : ∑ j, wM j * (1 - L.q) ^ m ≤ (1 - L.q) ^ (m + 1) := by
      rw [← Finset.sum_mul, pow_succ, mul_comm ((1 - L.q) ^ m)]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
    refine ⟨(D b)ᴴ * Fc * D b, turn_closed L s Fc hFcA b hb, ?_⟩
    have hEb : (D b)ᴴ * E1 * D b = E := unit_back _ _ (D_unitary b hb)
    have := small_conj (D b) (D_unitary b hb) (small_mono hsmall hbound)
    rwa [Matrix.mul_sub, Matrix.sub_mul, hEb] at this


/-- Every matrix real in the form, between nought and the vector's size, is in every set. -/
theorem effects_in_every_set (E : M2) (hE : PCf E) (s : S) : E ∈ A s := by
  apply L.closed
  intro δ hδ
  have hq1 := q_le_one_step L.toStepLaws s
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by linarith [L.q_pos] : 1 - L.q < 1)
  obtain ⟨F, hF, hs⟩ := retry_signs L m E hE s
  exact ⟨F, hF, small_mono hs hm.le⟩

/-- Every positive contraction is in every set. -/
theorem contractions_in_every_set (E : M2) (h : APFTarget.PosContraction E) (s : S) : E ∈ A s :=
  effects_in_every_set L E (PCf_of_posContraction E h) s

end Laws2

/-! ## 5. What members of a family meeting the step laws come near meets the laws -/

theorem small_Py (v : ℂ) (hv : ‖v‖ = 1) : Small 1 (Py v) := fun x => by
  have key : form (Py v) x = (1 / 2 : ℂ) * (star (x 0) * x 0 + star (x 0) * v * x 1 + star (x 1) * star v * x 0 +
      star (x 1) * x 1) := by
    simp only [form, Py, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  have hnsq : nsq x = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    simp only [nsq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  rw [key, hnsq, one_mul]
  calc ‖(1 / 2 : ℂ) * (star (x 0) * x 0 + star (x 0) * v * x 1 + star (x 1) * star v * x 0 + star (x 1) * x 1)‖
      ≤ (1 / 2) * (‖x 0‖ * ‖x 0‖ + ‖x 0‖ * ‖x 1‖ + ‖x 1‖ * ‖x 0‖ + ‖x 1‖ * ‖x 1‖) := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))) (le_of_eq ?_))) (le_of_eq ?_))
        · rw [norm_mul, norm_star]
        · rw [norm_mul, norm_mul, norm_star, hv, mul_one]
        · rw [norm_mul, norm_mul, norm_star, norm_star, hv, mul_one]
        · rw [norm_mul, norm_star]
    _ ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

theorem small_smul_abs {a : ℝ} {X : M2} (c : ℝ) (hX : Small a X) : Small (|c| * a) (((c : ℝ) : ℂ) • X) :=
  fun x => by
  rw [form_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX x) (abs_nonneg c)

theorem unitary_DQD (α Q β : M2) (hα : αᴴ * α = 1) (hQ : Qᴴ * Q = 1) (hβ : βᴴ * β = 1) :
    (α * Q * β)ᴴ * (α * Q * β) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc βᴴ * (Qᴴ * αᴴ) * (α * Q * β) = βᴴ * (Qᴴ * (αᴴ * α) * Q) * β := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hα, Matrix.mul_one, hQ, Matrix.mul_one, hβ]

theorem near_mix (n : ℕ) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (M : Fin n → M2) (hM : ∀ j, (M j)ᴴ * M j = 1)
    (F G : Fin n → M2) (δ : ℝ) (h : ∀ j, Small δ (F j - G j)) :
    Small (∑ j, w j * δ) (∑ j, ((w j : ℝ) : ℂ) • ((M j)ᴴ * F j * M j) -
      ∑ j, ((w j : ℝ) : ℂ) • ((M j)ᴴ * G j * M j)) := by
  rw [← Finset.sum_sub_distrib]
  have e : ∀ j, ((w j : ℝ) : ℂ) • ((M j)ᴴ * F j * M j) - ((w j : ℝ) : ℂ) • ((M j)ᴴ * G j * M j) =
      ((w j : ℝ) : ℂ) • ((M j)ᴴ * (F j - G j) * M j) := by
    intro j; rw [← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  simp_rw [e]
  exact small_finsum _ _ _ (fun j _ => small_smul (w j) (hw j) (small_conj (M j) (hM j) (h j)))

theorem approached_bnd {S : Type} {R : S → Set M2} (L : StepLaws R) (s : S) (X : M2) (hX : X ∈ Approached R s) :
    Small 1 X := fun x => by
  rw [one_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hn := nsq_nonneg x
  obtain ⟨F, hF, hFs⟩ := hX (ε / (nsq x + 1)) (by positivity)
  have h1 := L.bnd s F hF x
  have h2 := hFs x
  have e : form X x = form F x - form (F - X) x := by rw [form_sub]; ring
  have h3 : ε / (nsq x + 1) * nsq x ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  calc ‖form X x‖ ≤ ‖form F x‖ + ‖form (F - X) x‖ := by rw [e]; exact norm_sub_le _ _
    _ ≤ 1 * nsq x + ε / (nsq x + 1) * nsq x := add_le_add h1 h2
    _ ≤ nsq x + ε := by linarith

theorem approached_laws {S : Type} {R : S → Set M2} (L : StepLaws R) : Nonempty (Laws (Approached R)) := by
  refine ⟨{ zero_mem := ?_, one_mem := ?_, bnd := approached_bnd L, turnAt := ?_, read := ?_, q := L.q, q_pos := L.q_pos, quarter := ?_, closed := ?_ }⟩
  · intro s δ hδ; exact ⟨0, L.zero_mem s, by rw [sub_self]; exact small_zero δ hδ.le⟩
  · intro s δ hδ; exact ⟨1, L.one_mem s, by rw [sub_self]; exact small_zero δ hδ.le⟩
  · intro s
    have T := L.turnAt s
    exact {
      n := T.n
      w := T.w
      u := T.u
      w_nonneg := T.w_nonneg
      w_sum := T.w_sum
      u_unit := T.u_unit
      j0 := T.j0
      w0_pos := T.w0_pos
      w0_lt := T.w0_lt
      u0_free := T.u0_free
      turn := fun F hF δ hδ => by
        choose F' hF'R hF's using fun j => hF j δ hδ
        refine ⟨_, T.turn F' hF'R, ?_⟩
        have := near_mix T.n T.w T.w_nonneg (fun j => D (T.u j)) (fun j => D_unitary _ (T.u_unit j)) F' F δ hF's
        rwa [← Finset.sum_mul, T.w_sum, one_mul] at this }
  · intro s
    obtain ⟨v, k, wR, pos, x, t, hv, hwR, hx, hp, hn, hR⟩ := L.read s
    refine ⟨v, k, wR, pos, x, t, hv, hwR, hx, hp, hn, fun F hF δ hδ => ?_⟩
    choose F' hF'R hF's using fun j => hF j (δ / 2) (by linarith)
    refine ⟨_, hR F' hF'R, ?_⟩
    have hsum2 : ∑ j, wR j = 2 := by
      have e : ∀ j, wR j = (if pos j then wR j else 0) + (if pos j then 0 else wR j) := by
        intro j; split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, hp, hn]; norm_num
    have hdj : ∀ j, |wR j * (form (F' j) (x j)).re - wR j * (form (F j) (x j)).re| ≤ wR j * (δ / 2) := by
      intro j
      rw [← mul_sub, abs_mul, abs_of_nonneg (hwR j), ← Complex.sub_re, ← form_sub]
      apply mul_le_mul_of_nonneg_left _ (hwR j)
      calc |(form (F' j - F j) (x j)).re| ≤ ‖form (F' j - F j) (x j)‖ := Complex.abs_re_le_norm _
        _ ≤ δ / 2 * nsq (x j) := hF's j (x j)
        _ = δ / 2 := by rw [hx j, mul_one]
    have e : (∑ j, ((wR j * (form (F' j) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v)) -
        ∑ j, ((wR j * (form (F j) (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v) =
        ∑ j, ((wR j * (form (F' j) (x j)).re - wR j * (form (F j) (x j)).re : ℝ) : ℂ) •
          Py (if pos j then v else -v) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← sub_smul]; push_cast; rfl
    rw [e]
    have hs := small_finsum Finset.univ (fun j => |wR j * (form (F' j) (x j)).re - wR j * (form (F j) (x j)).re| * 1) _
      (fun j _ => small_smul_abs _ (small_Py (if pos j then v else -v) (by split_ifs <;> simp [hv])))
    refine small_mono hs ?_
    calc ∑ j, |wR j * (form (F' j) (x j)).re - wR j * (form (F j) (x j)).re| * 1 ≤ ∑ j, wR j * (δ / 2) :=
          Finset.sum_le_sum (fun j _ => by rw [mul_one]; exact hdj j)
      _ = δ := by rw [← Finset.sum_mul, hsum2]; ring
  · intro s
    obtain ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hcomb⟩ := L.quarter s
    refine ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, Wm, sM, hwS, hwM, hq, hsum, hα, hβ, hγ,
      fun FS FM hFS hFM δ hδ => ?_⟩
    choose FS' hFS'R hFS's using fun j => hFS j δ hδ
    choose FM' hFM'R hFM's using fun j => hFM j δ hδ
    refine ⟨_, hcomb FS' FM' hFS'R hFM'R, ?_⟩
    have h1 := near_mix m wS hwS (fun j => D (α j) * Q * D (β j))
      (fun j => unitary_DQD _ _ _ (D_unitary _ (hα j)) hQ (D_unitary _ (sign_unit _ (hβ j)))) FS' FS δ hFS's
    have h2 := near_mix m' wM hwM (fun j => Wm j) (fun j => hγ j) FM' FM δ hFM's
    have h3 := small_add h1 h2
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum, one_mul] at h3
    have e : ∀ a b c d : M2, a + b - (c + d) = (a - c) + (b - d) := fun a b c d => by abel
    rw [e]; exact h3
  · intro s E h δ hδ
    obtain ⟨F, hF, hFE⟩ := h (δ / 2) (by linarith)
    obtain ⟨F', hF'R, hF'F⟩ := hF (δ / 2) (by linarith)
    have := small_trans hF'F hFE
    rw [add_halves] at this
    exact ⟨F', hF'R, this⟩

/-- For any family meeting the step laws, every matrix real in the form between nought and the vector's size is as
near as one likes to a member of every set. -/
theorem every_effect_approached_by_members {S : Type} {R : S → Set M2} (L : StepLaws R) (E : M2) (hE : PCf E)
    (s : S) (ε : ℝ) (hε : 0 < ε) : ∃ F ∈ R s, Small ε (F - E) := by
  obtain ⟨L'⟩ := approached_laws L
  exact effects_in_every_set L' E hE s ε hε

/-- For any family meeting the step laws, every positive contraction is nearer than ε, in both parts of every entry,
to a member of every set. -/
theorem every_positive_contraction_near_a_member {S : Type} {R : S → Set M2} (L : StepLaws R) (E : M2)
    (h : APFTarget.PosContraction E) (s : S) (ε : ℝ) (hε : 0 < ε) : ∃ F ∈ R s, APFTarget.Near ε F E := by
  obtain ⟨F, hF, hs⟩ := every_effect_approached_by_members L E (PCf_of_posContraction E h) s (ε / 3) (by linarith)
  refine ⟨F, hF, fun i j => ?_⟩
  have hij := small_entries hs i j
  rw [Matrix.sub_apply] at hij
  exact ⟨lt_of_le_of_lt ((Complex.abs_re_le_norm _).trans hij) (by linarith),
    lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans hij) (by linarith)⟩

/-! ## 7. These laws ask less than the redrawn ones -/

/-- Every family meeting the redrawn step laws, whose misses turn about the third axis, meets these. -/
theorem stepLaws_of_redrawn {S : Type} {A : S → Set M2} (L : APFSib.Steering2.StepLaws A) : Nonempty (StepLaws A) :=
  ⟨{ zero_mem := L.zero_mem
     one_mem := L.one_mem
     bnd := L.bnd
     turnAt := fun s =>
      { n := (L.turnAt s).n
        w := (L.turnAt s).w
        u := (L.turnAt s).u
        w_nonneg := (L.turnAt s).w_nonneg
        w_sum := (L.turnAt s).w_sum
        u_unit := (L.turnAt s).u_unit
        j0 := (L.turnAt s).j0
        w0_pos := (L.turnAt s).w0_pos
        w0_lt := (L.turnAt s).w0_lt
        u0_free := (L.turnAt s).u0_free
        turn := (L.turnAt s).turn }
     read := L.read
     q := L.q
     q_pos := L.q_pos
     quarter := fun s => by
      obtain ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, γ, sM, hwS, hwM, hq, hsum, hα, hβ, hγ, hcomb⟩ := L.quarter s
      exact ⟨Q, hQ, h00, h01, m, wS, α, β, sS, m', wM, fun j => D (γ j), sM, hwS, hwM, hq, hsum, hα, hβ,
        fun j => D_unitary _ (hγ j), hcomb⟩ }⟩

end APFSib.Steering3
