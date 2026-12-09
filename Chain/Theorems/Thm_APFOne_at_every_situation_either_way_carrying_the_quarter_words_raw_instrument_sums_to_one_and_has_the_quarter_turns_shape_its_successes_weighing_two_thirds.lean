/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 297, 2026-11-29; not gated, not reviewed)
name: APFOne_at_every_situation_either_way_carrying_the_quarter_words_raw_instrument_sums_to_one_and_has_the_quarter_turns_shape_its_successes_weighing_two_thirds
title: At every situation, whichever way carries, the quarter word's raw instrument sums to one and has the quarter
 turn's shape, its successes weighing two thirds and its misses each unitary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 13:31 Pacific: "Sounds good proceed". Sib's MSG_239 (13:09): "For
 your quarterRaw. Make it a RawInst Sit, with one sum theorem and one shape theorem in the main theorem's hQ form".
 Sib's assembly (row 154: readCoin_turned, shift_even, rClass_CXY, the main theorem's hQ). Pass 297's Def, its link
 theorem, and the two theorem files drawn with this one.
status: Theorems about the quarter-turn one world as filed, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (quarter_sum_of) Thirty-two maps, each one over the root of 48 times a power of i times T, where T's sixteen
    successes are a unit times a turn about the third axis, R and a sign, T's sixteen misses are unitary, and R's
    square is twice the identity, have their squares sum to one.
 2. (quarter_shape_of) The same maps, successes first, have the quarter turn's shape of row 154's hQ: the quarter
    turn R over the root of two, unitary with its top row of norm a half; each success's sandwich a twenty-fourth of
    the turned quarter turn's; each miss's a forty-eighth of a unitary's; the successes' weights summing to two
    thirds and all to one.
 3. (quarterK1_class) At each class place, with the partner holding Sib's class coin, the maps are the table.
 4. (quarterRaw_K) At every situation, whichever way carries, each of the quarter word's 32 operators is one over the
    root of 48 times a power of i times the table at the situation's class place.
 5. (quarterRaw_sum, quarterRaw_shape) So at every situation the quarter word's raw instrument sums to one and has
    row 154's hQ shape with q two thirds.
note: That the 32 branches are all the branches the world's run has is not typed here. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_quarter_words_maps_moved_by_an_even_step_with_the_partners_coin_turned_are_each_turned_by_a_unit_and_with_the_second_way_carrying_they_are_the_same
import Theorems.Thm_APFOne_at_each_of_the_twelve_class_places_the_quarter_words_successes_are_a_unit_times_a_turn_a_quarter_turn_twice_over_and_a_sign_and_its_misses_are_unitary
import Theorems.Thm_APFOne_at_each_of_the_twelve_class_places_the_quarter_words_32_branch_maps_read_from_the_worlds_runs_are_the_table_of_gaussian_matrices

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord
open scoped Matrix

namespace APFOne.QuarterRaw

/-! ## 1. The sum and the shape of thirty-two such maps -/

theorem sign_norm' (β : ℂ) (h : β = 1 ∨ β = -1) : ‖β‖ = 1 := by
  rcases h with h | h <;> simp [h]

theorem D_smul_mid (α β c : ℂ) (R : M2) : D α * (c • R) * D β = c • (D α * R * D β) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem succ_ct (κ α β : ℂ) (R : M2) (hκ : Complex.normSq κ = 1) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hR : Rᴴ * R = (2 : ℂ) • 1) :
    (κ • (D α * R * D β))ᴴ * (κ • (D α * R * D β)) = (2 : ℂ) • 1 := by
  rw [APFSib.WorldInst.smul_ct_mul_self, hκ]
  have hA := D_unitary α hα
  have hB := D_unitary β hβ
  have e : (D α * R * D β)ᴴ * (D α * R * D β) = (D β)ᴴ * (Rᴴ * ((D α)ᴴ * D α) * R) * D β := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hA, Matrix.mul_one, hR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hB]
  simp

theorem normSq_scale' (T : ℝ) (hT : 0 < T) : Complex.normSq (scale T) = 1 / T := by
  have h := normSq_scale T hT
  field_simp
  linarith

/-- The sum: thirty-two maps, the successes a unit times a turn, the quarter turn twice over and a sign, and the
misses unitary, each scaled by one over the root of 48 and turned by a power of i, have their squares sum to one. -/
theorem quarter_sum_of (K T : Fin 32 → M2) (R : M2) (κ α β : Fin 16 → ℂ) (m : Fin 32 → ℕ)
    (hK : ∀ j, K j = scale 48 • (Complex.I ^ m j • T j))
    (hT : ∀ i : Fin 16, T (Fin.castAdd 16 i) = κ i • (D (α i) * R * D (β i)))
    (hκ : ∀ i, Complex.normSq (κ i) = 1) (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ i, β i = 1 ∨ β i = -1)
    (hM : ∀ i : Fin 16, (T (Fin.natAdd 16 i))ᴴ * T (Fin.natAdd 16 i) = 1) (hR : Rᴴ * R = (2 : ℂ) • 1) :
    ∑ j, (K j)ᴴ * K j = 1 := by
  have e1 : ∀ j, (K j)ᴴ * K j = (((1 / 48 : ℝ)) : ℂ) • ((T j)ᴴ * T j) := by
    intro j
    rw [hK, APFSib.WorldInst.smul_ct_mul_self, APFSib.WorldInst.smul_ct_mul_self, APFSib.WorldInst.normSq_I_pow,
      normSq_scale' 48 (by norm_num)]
    simp
  simp only [e1]
  rw [← Finset.smul_sum]
  have hs : ∑ j : Fin 32, (T j)ᴴ * T j = (48 : ℂ) • (1 : M2) := by
    show ∑ j : Fin (16 + 16), (T j)ᴴ * T j = _
    rw [Fin.sum_univ_add]
    simp only [hT, hM]
    simp only [succ_ct _ _ _ R (hκ _) (hα _) (sign_norm' _ (hβ _)) hR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
    norm_num
  rw [hs, smul_smul]
  norm_num

theorem scale_ne_zero (T : ℝ) (hT : 0 < T) : scale T ≠ 0 := by
  intro h
  have := normSq_scale T hT
  rw [h, map_zero, zero_mul] at this
  exact zero_ne_one this

/-- The shape: the same thirty-two, read as the quarter instrument, successes first. -/
theorem quarter_shape_of (K T : Fin 32 → M2) (R : M2) (κ α β : Fin 16 → ℂ) (m : Fin 32 → ℕ)
    (hK : ∀ j, K j = scale 48 • (Complex.I ^ m j • T j))
    (hT : ∀ i : Fin 16, T (Fin.castAdd 16 i) = κ i • (D (α i) * R * D (β i)))
    (hκ : ∀ i, Complex.normSq (κ i) = 1) (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ i, β i = 1 ∨ β i = -1)
    (hM : ∀ i : Fin 16, (T (Fin.natAdd 16 i))ᴴ * T (Fin.natAdd 16 i) = 1) (hR : Rᴴ * R = (2 : ℂ) • 1)
    (hR0 : Complex.normSq (R 0 0) = 1) (hR1 : Complex.normSq (R 0 1) = 1) :
    ∃ (mm mm' : ℕ) (e : Fin 32 ≃ Fin mm ⊕ Fin mm') (Qm : M2) (wS : Fin mm → ℝ) (α' β' : Fin mm → ℂ)
      (wM : Fin mm' → ℝ) (Wm : Fin mm' → M2),
      Qmᴴ * Qm = 1 ∧ Complex.normSq (Qm 0 0) = 1 / 2 ∧ Complex.normSq (Qm 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ 2 / 3 ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α' i‖ = 1) ∧ (∀ i, β' i = 1 ∨ β' i = -1) ∧ (∀ i, (Wm i)ᴴ * Wm i = 1) ∧
      (∀ i F, (K (e.symm (Sum.inl i)))ᴴ * F * K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α' i) * Qm * D (β' i))ᴴ * F * (D (α' i) * Qm * D (β' i)))) ∧
      (∀ i F, (K (e.symm (Sum.inr i)))ᴴ * F * K (e.symm (Sum.inr i)) = ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i)) := by
  have h48 := normSq_scale' 48 (by norm_num)
  have h2 := normSq_scale' 2 (by norm_num)
  have hne := scale_ne_zero 2 (by norm_num)
  refine ⟨16, 16, (finSumFinEquiv (m := 16) (n := 16)).symm, scale 2 • R, fun _ => 1 / 24, α, β, fun _ => 1 / 48,
    fun i => T (Fin.natAdd 16 i), ?_, ?_, ?_, fun _ => by norm_num, fun _ => by norm_num, ?_, ?_, hα, hβ, hM, ?_, ?_⟩
  · rw [APFSib.WorldInst.smul_ct_mul_self, h2, hR, smul_smul]
    norm_num
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, h2, hR0]
    norm_num
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, h2, hR1]
    norm_num
  · simp
    norm_num
  · simp
    norm_num
  · intro i F
    simp only [Equiv.symm_symm]
    rw [show (finSumFinEquiv (m := 16) (n := 16) (Sum.inl i)) = Fin.castAdd 16 i from rfl, hK, hT i]
    have hV : D (α i) * R * D (β i) = (scale 2)⁻¹ • (D (α i) * (scale 2 • R) * D (β i)) := by
      rw [D_smul_mid, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hV, smul_smul, smul_smul, smul_smul, APFSib.WorldInst.smul_sandwich]
    congr 1
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, h48, APFSib.WorldInst.normSq_I_pow, hκ,
      Complex.normSq_inv, h2]
    norm_num
  · intro i F
    simp only [Equiv.symm_symm]
    rw [show (finSumFinEquiv (m := 16) (n := 16) (Sum.inr i)) = Fin.natAdd 16 i from rfl, hK, smul_smul,
      APFSib.WorldInst.smul_sandwich]
    congr 1
    rw [Complex.normSq_mul, h48, APFSib.WorldInst.normSq_I_pow]
    norm_num

/-! ## 2. At the class places, with Sib's class coin -/

/-- At each class place, with the partner holding Sib's class coin, the 32 maps are the table. -/
theorem quarterK1_class (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) :
    quarterK1 c ⟨x, y, 0⟩ (rClass c x y) j = qwKtab c x y j := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [rClass_000]
    exact quarterK1_class_c0_000 j
  · rw [rClass_001]
    exact quarterK1_class_c0_010 j
  · rw [rClass_010]
    exact quarterK1_class_c0_100 j
  · rw [rClass_011]
    exact quarterK1_class_c0_110 j
  · rw [rClass_100]
    exact quarterK1_class_c1_000 j
  · rw [rClass_101]
    exact quarterK1_class_c1_010 j
  · rw [rClass_110]
    exact quarterK1_class_c1_100 j
  · rw [rClass_111]
    exact quarterK1_class_c1_110 j
  · rw [rClass_200]
    exact quarterK1_class_c2_000 j
  · rw [rClass_201]
    exact quarterK1_class_c2_010 j
  · rw [rClass_210]
    exact quarterK1_class_c2_100 j
  · rw [rClass_211]
    exact quarterK1_class_c2_110 j

/-! ## 3. At every situation -/

/-- At every situation, whichever way carries, each operator is one over the root of 48 times a power of i times the
table at the situation's class place. -/
theorem quarterRaw_K (s : Sit) : ∃ m : Fin 32 → ℕ, ∀ j : Fin 32,
    (quarterRaw s).K j = scale 48 • (Complex.I ^ m j • qwKtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) j) := by
  obtain ⟨b, c, p⟩ := s
  obtain ⟨n, hn⟩ := readCoin_turned c p
  obtain ⟨hx, hy⟩ := shift_even p
  have hmove : ∀ j, ∃ k : ℕ, quarterK1 c p (readCoin c p) j = Complex.I ^ k • qwKtab c (p.x % 2) (p.y % 2) j := by
    intro j
    obtain ⟨k, hk⟩ := quarterK1_move c (APFOne.TubeForm.classOf p) (shiftOf p) hx hy
      (rClass c (p.x % 2) (p.y % 2)) n j
    rw [show APFOne.TubeForm.vadd (APFOne.TubeForm.classOf p) (shiftOf p) = p from APFOne.TubeForm.vadd_vsub_self p _,
      ← hn] at hk
    have hc : quarterK1 c (APFOne.TubeForm.classOf p) (rClass c (p.x % 2) (p.y % 2)) j = qwKtab c (p.x % 2) (p.y % 2) j :=
      quarterK1_class c (p.x % 2) (p.y % 2) (Int.emod_two_eq_zero_or_one p.x) (Int.emod_two_eq_zero_or_one p.y) j
    exact ⟨k, by rw [hk, hc]⟩
  choose m hm using hmove
  refine ⟨m, fun j => ?_⟩
  show scale 48 • (if b then quarterK1 c p (readCoin c p) j else quarterK2 c p (readCoin c p) j) = _
  rw [quarterK2_eq, ite_self, hm j]

/-- At every situation, whichever way carries, the quarter word's raw instrument sums to one. -/
theorem quarterRaw_sum (s : Sit) : ∑ j, ((quarterRaw s).K j)ᴴ * (quarterRaw s).K j = 1 := by
  obtain ⟨m, hm⟩ := quarterRaw_K s
  obtain ⟨R, κ, α, β, hT, hκ, hα, hβ, hM, hR, -, -⟩ := qwKtab_fit s.2.1 (s.2.2.x % 2) (s.2.2.y % 2)
    (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _)
  exact quarter_sum_of (quarterRaw s).K _ R κ α β m hm hT hκ hα hβ hM hR

/-- At every situation, whichever way carries, the quarter word's raw instrument has row 154's quarter shape, its
successes weighing two thirds. -/
theorem quarterRaw_shape (s : Sit) :
    ∃ (m m' : ℕ) (e : Fin (quarterRaw s).n ≃ Fin m ⊕ Fin m') (Qm : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2),
      Qmᴴ * Qm = 1 ∧ Complex.normSq (Qm 0 0) = 1 / 2 ∧ Complex.normSq (Qm 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ 2 / 3 ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, (Wm i)ᴴ * Wm i = 1) ∧
      (∀ i F, ((quarterRaw s).K (e.symm (Sum.inl i)))ᴴ * F * (quarterRaw s).K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Qm * D (β i))ᴴ * F * (D (α i) * Qm * D (β i)))) ∧
      (∀ i F, ((quarterRaw s).K (e.symm (Sum.inr i)))ᴴ * F * (quarterRaw s).K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i)) := by
  obtain ⟨m, hm⟩ := quarterRaw_K s
  obtain ⟨R, κ, α, β, hT, hκ, hα, hβ, hM, hR, hR0, hR1⟩ := qwKtab_fit s.2.1 (s.2.2.x % 2) (s.2.2.y % 2)
    (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _)
  exact quarter_shape_of (quarterRaw s).K _ R κ α β m hm hT hκ hα hβ hM hR hR0 hR1

end APFOne.QuarterRaw
