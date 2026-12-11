/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 297, 2026-11-29; not gated, not reviewed)
name: APFOne_at_each_of_the_twelve_class_places_the_quarter_words_successes_are_a_unit_times_a_turn_a_quarter_turn_twice_over_and_a_sign_and_its_misses_are_unitary
title: At each of the twelve class places, the quarter word's 16 successes are each a unit times a turn about the third
 axis, one quarter turn twice over and a sign, and its 16 misses are each unitary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 13:31 Pacific: "Sounds good proceed". Sib's MSG_239 (13:09): "For
 your quarterRaw. Make it a RawInst Sit, with one sum theorem and one shape theorem in the main theorem's hQ form".
 Pass 297's Def (qwKtab, Dg, qwGtab, qwRg, qwKap, qwAlp, qwBet) and its link theorem (the table is the world's maps).
 Sib's assembly (row 154: D, fin3_cases).
status: Theorems about the table at the twelve class places, checked by evaluation over the Gaussian whole numbers.
 Nothing is derived from the inputs.
statement: in words.
 1. (map_smul_toC, map_ct_toC, map_Dg, map_one_toC, normSq_toC, class_facts_of) A table of Gaussian whole matrices
    whose successes are a unit times Dg of a unit times one matrix times Dg of a sign, whose misses are unitary, and
    whose one matrix has its square twice the identity with a top row of norm one, has the same facts once carried
    to the complex numbers.
 2. (map_cC_XY, succ_cC_XY, miss_cC_XY, R_cC_XY, units_cC_XY) At context C and class place (X, Y, 0): the complex
    table is the Gaussian table carried over; each success is qwKap times Dg qwAlp times qwRg times Dg qwBet; each
    miss is unitary; qwRg's square is twice the identity, its top row of norm one; the units have norm one and each
    qwBet is one or minus one.
 3. (fit_of, qwKtab_fit) So at each of the twelve, the complex table has some R, units and signs with its successes
    a unit times D of a unit times R times D of a sign, its misses unitary, R's square twice the identity and R's top
    row of norm one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Theorems.Thm_APFSib_at_every_situation_either_way_carrying_the_one_worlds_clean_gadget_and_x_reading_have_the_turns_and_readings_shapes_and_with_a_quarter_instrument_give_the_effect_and_state_parts

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord
open scoped Matrix

namespace APFOne.QuarterRaw

/-! ## 1. From the Gaussian whole numbers to the complex numbers -/

theorem map_smul_toC (k : GaussianInt) (A : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (k • A).map GaussianInt.toComplex = GaussianInt.toComplex k • A.map GaussianInt.toComplex := by
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

theorem map_ct_toC (A : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (Aᴴ).map GaussianInt.toComplex = (A.map GaussianInt.toComplex)ᴴ := by
  ext a b
  simp [Matrix.map_apply, Matrix.conjTranspose_apply, GaussianInt.toComplex_star]

theorem map_Dg (u : GaussianInt) : (Dg u).map GaussianInt.toComplex = D (GaussianInt.toComplex u) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Dg, D]

theorem map_one_toC : (1 : Matrix (Fin 2) (Fin 2) GaussianInt).map GaussianInt.toComplex = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem normSq_toC (z : GaussianInt) : Complex.normSq (GaussianInt.toComplex z) = (z.norm : ℝ) :=
  (GaussianInt.intCast_real_norm z).symm

/-- The facts at a class place carried from the Gaussian whole numbers to the complex numbers. -/
theorem class_facts_of (G : Fin 32 → Matrix (Fin 2) (Fin 2) GaussianInt) (Rg : Matrix (Fin 2) (Fin 2) GaussianInt)
    (κ α β : Fin 16 → GaussianInt)
    (hS : ∀ i : Fin 16, G (Fin.castAdd 16 i) = κ i • (Dg (α i) * Rg * Dg (β i)))
    (hM : ∀ i : Fin 16, (G (Fin.natAdd 16 i))ᴴ * G (Fin.natAdd 16 i) = 1)
    (hR : Rgᴴ * Rg = (2 : GaussianInt) • 1 ∧ (Rg 0 0).norm = 1 ∧ (Rg 0 1).norm = 1)
    (hU : ∀ i : Fin 16, (κ i).norm = 1 ∧ (α i).norm = 1 ∧ (β i = 1 ∨ β i = -1)) :
    (∀ i : Fin 16, (G (Fin.castAdd 16 i)).map GaussianInt.toComplex = GaussianInt.toComplex (κ i) •
        (D (GaussianInt.toComplex (α i)) * Rg.map GaussianInt.toComplex * D (GaussianInt.toComplex (β i)))) ∧
    (∀ i : Fin 16, ((G (Fin.natAdd 16 i)).map GaussianInt.toComplex)ᴴ * (G (Fin.natAdd 16 i)).map GaussianInt.toComplex = 1) ∧
    (Rg.map GaussianInt.toComplex)ᴴ * Rg.map GaussianInt.toComplex = (2 : ℂ) • 1 ∧
    Complex.normSq (Rg.map GaussianInt.toComplex 0 0) = 1 ∧ Complex.normSq (Rg.map GaussianInt.toComplex 0 1) = 1 ∧
    (∀ i : Fin 16, Complex.normSq (GaussianInt.toComplex (κ i)) = 1 ∧ Complex.normSq (GaussianInt.toComplex (α i)) = 1 ∧
      (GaussianInt.toComplex (β i) = 1 ∨ GaussianInt.toComplex (β i) = -1)) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · rw [hS i, map_smul_toC, Matrix.map_mul, Matrix.map_mul, map_Dg, map_Dg]
  · rw [← map_ct_toC, ← Matrix.map_mul, hM i, map_one_toC]
  · rw [← map_ct_toC, ← Matrix.map_mul, hR.1, map_smul_toC, map_one_toC, map_ofNat]
  · rw [Matrix.map_apply, normSq_toC, hR.2.1]
    simp
  · rw [Matrix.map_apply, normSq_toC, hR.2.2]
    simp
  · obtain ⟨h1, h2, h3⟩ := hU i
    refine ⟨by rw [normSq_toC, h1]; simp, by rw [normSq_toC, h2]; simp, ?_⟩
    rcases h3 with h | h
    · left; rw [h, map_one]
    · right; rw [h, map_neg, map_one]

theorem norm_of_normSq' (z : ℂ) (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  have h2 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h
  have hn := norm_nonneg z
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-! ## 2. The twelve class places -/

theorem map_c0_00 (j : Fin 32) : qwKtab 0 0 0 j = (qwGtab 0 0 0 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c0_00 : ∀ i : Fin 16, qwGtab 0 0 0 (Fin.castAdd 16 i) =
    qwKap 0 0 0 i • (Dg (qwAlp 0 0 0 i) * qwRg 0 0 0 * Dg (qwBet 0 0 0 i)) := by
  decide

theorem miss_c0_00 : ∀ i : Fin 16, (qwGtab 0 0 0 (Fin.natAdd 16 i))ᴴ * qwGtab 0 0 0 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c0_00 : (qwRg 0 0 0)ᴴ * qwRg 0 0 0 = (2 : GaussianInt) • 1 ∧ (qwRg 0 0 0 0 0).norm = 1 ∧
    (qwRg 0 0 0 0 1).norm = 1 := by
  decide

theorem units_c0_00 : ∀ i : Fin 16, (qwKap 0 0 0 i).norm = 1 ∧ (qwAlp 0 0 0 i).norm = 1 ∧
    (qwBet 0 0 0 i = 1 ∨ qwBet 0 0 0 i = -1) := by
  decide

theorem map_c0_01 (j : Fin 32) : qwKtab 0 0 1 j = (qwGtab 0 0 1 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c0_01 : ∀ i : Fin 16, qwGtab 0 0 1 (Fin.castAdd 16 i) =
    qwKap 0 0 1 i • (Dg (qwAlp 0 0 1 i) * qwRg 0 0 1 * Dg (qwBet 0 0 1 i)) := by
  decide

theorem miss_c0_01 : ∀ i : Fin 16, (qwGtab 0 0 1 (Fin.natAdd 16 i))ᴴ * qwGtab 0 0 1 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c0_01 : (qwRg 0 0 1)ᴴ * qwRg 0 0 1 = (2 : GaussianInt) • 1 ∧ (qwRg 0 0 1 0 0).norm = 1 ∧
    (qwRg 0 0 1 0 1).norm = 1 := by
  decide

theorem units_c0_01 : ∀ i : Fin 16, (qwKap 0 0 1 i).norm = 1 ∧ (qwAlp 0 0 1 i).norm = 1 ∧
    (qwBet 0 0 1 i = 1 ∨ qwBet 0 0 1 i = -1) := by
  decide

theorem map_c0_10 (j : Fin 32) : qwKtab 0 1 0 j = (qwGtab 0 1 0 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c0_10 : ∀ i : Fin 16, qwGtab 0 1 0 (Fin.castAdd 16 i) =
    qwKap 0 1 0 i • (Dg (qwAlp 0 1 0 i) * qwRg 0 1 0 * Dg (qwBet 0 1 0 i)) := by
  decide

theorem miss_c0_10 : ∀ i : Fin 16, (qwGtab 0 1 0 (Fin.natAdd 16 i))ᴴ * qwGtab 0 1 0 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c0_10 : (qwRg 0 1 0)ᴴ * qwRg 0 1 0 = (2 : GaussianInt) • 1 ∧ (qwRg 0 1 0 0 0).norm = 1 ∧
    (qwRg 0 1 0 0 1).norm = 1 := by
  decide

theorem units_c0_10 : ∀ i : Fin 16, (qwKap 0 1 0 i).norm = 1 ∧ (qwAlp 0 1 0 i).norm = 1 ∧
    (qwBet 0 1 0 i = 1 ∨ qwBet 0 1 0 i = -1) := by
  decide

theorem map_c0_11 (j : Fin 32) : qwKtab 0 1 1 j = (qwGtab 0 1 1 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c0_11 : ∀ i : Fin 16, qwGtab 0 1 1 (Fin.castAdd 16 i) =
    qwKap 0 1 1 i • (Dg (qwAlp 0 1 1 i) * qwRg 0 1 1 * Dg (qwBet 0 1 1 i)) := by
  decide

theorem miss_c0_11 : ∀ i : Fin 16, (qwGtab 0 1 1 (Fin.natAdd 16 i))ᴴ * qwGtab 0 1 1 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c0_11 : (qwRg 0 1 1)ᴴ * qwRg 0 1 1 = (2 : GaussianInt) • 1 ∧ (qwRg 0 1 1 0 0).norm = 1 ∧
    (qwRg 0 1 1 0 1).norm = 1 := by
  decide

theorem units_c0_11 : ∀ i : Fin 16, (qwKap 0 1 1 i).norm = 1 ∧ (qwAlp 0 1 1 i).norm = 1 ∧
    (qwBet 0 1 1 i = 1 ∨ qwBet 0 1 1 i = -1) := by
  decide

theorem map_c1_00 (j : Fin 32) : qwKtab 1 0 0 j = (qwGtab 1 0 0 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c1_00 : ∀ i : Fin 16, qwGtab 1 0 0 (Fin.castAdd 16 i) =
    qwKap 1 0 0 i • (Dg (qwAlp 1 0 0 i) * qwRg 1 0 0 * Dg (qwBet 1 0 0 i)) := by
  decide

theorem miss_c1_00 : ∀ i : Fin 16, (qwGtab 1 0 0 (Fin.natAdd 16 i))ᴴ * qwGtab 1 0 0 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c1_00 : (qwRg 1 0 0)ᴴ * qwRg 1 0 0 = (2 : GaussianInt) • 1 ∧ (qwRg 1 0 0 0 0).norm = 1 ∧
    (qwRg 1 0 0 0 1).norm = 1 := by
  decide

theorem units_c1_00 : ∀ i : Fin 16, (qwKap 1 0 0 i).norm = 1 ∧ (qwAlp 1 0 0 i).norm = 1 ∧
    (qwBet 1 0 0 i = 1 ∨ qwBet 1 0 0 i = -1) := by
  decide

theorem map_c1_01 (j : Fin 32) : qwKtab 1 0 1 j = (qwGtab 1 0 1 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c1_01 : ∀ i : Fin 16, qwGtab 1 0 1 (Fin.castAdd 16 i) =
    qwKap 1 0 1 i • (Dg (qwAlp 1 0 1 i) * qwRg 1 0 1 * Dg (qwBet 1 0 1 i)) := by
  decide

theorem miss_c1_01 : ∀ i : Fin 16, (qwGtab 1 0 1 (Fin.natAdd 16 i))ᴴ * qwGtab 1 0 1 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c1_01 : (qwRg 1 0 1)ᴴ * qwRg 1 0 1 = (2 : GaussianInt) • 1 ∧ (qwRg 1 0 1 0 0).norm = 1 ∧
    (qwRg 1 0 1 0 1).norm = 1 := by
  decide

theorem units_c1_01 : ∀ i : Fin 16, (qwKap 1 0 1 i).norm = 1 ∧ (qwAlp 1 0 1 i).norm = 1 ∧
    (qwBet 1 0 1 i = 1 ∨ qwBet 1 0 1 i = -1) := by
  decide

theorem map_c1_10 (j : Fin 32) : qwKtab 1 1 0 j = (qwGtab 1 1 0 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c1_10 : ∀ i : Fin 16, qwGtab 1 1 0 (Fin.castAdd 16 i) =
    qwKap 1 1 0 i • (Dg (qwAlp 1 1 0 i) * qwRg 1 1 0 * Dg (qwBet 1 1 0 i)) := by
  decide

theorem miss_c1_10 : ∀ i : Fin 16, (qwGtab 1 1 0 (Fin.natAdd 16 i))ᴴ * qwGtab 1 1 0 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c1_10 : (qwRg 1 1 0)ᴴ * qwRg 1 1 0 = (2 : GaussianInt) • 1 ∧ (qwRg 1 1 0 0 0).norm = 1 ∧
    (qwRg 1 1 0 0 1).norm = 1 := by
  decide

theorem units_c1_10 : ∀ i : Fin 16, (qwKap 1 1 0 i).norm = 1 ∧ (qwAlp 1 1 0 i).norm = 1 ∧
    (qwBet 1 1 0 i = 1 ∨ qwBet 1 1 0 i = -1) := by
  decide

theorem map_c1_11 (j : Fin 32) : qwKtab 1 1 1 j = (qwGtab 1 1 1 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c1_11 : ∀ i : Fin 16, qwGtab 1 1 1 (Fin.castAdd 16 i) =
    qwKap 1 1 1 i • (Dg (qwAlp 1 1 1 i) * qwRg 1 1 1 * Dg (qwBet 1 1 1 i)) := by
  decide

theorem miss_c1_11 : ∀ i : Fin 16, (qwGtab 1 1 1 (Fin.natAdd 16 i))ᴴ * qwGtab 1 1 1 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c1_11 : (qwRg 1 1 1)ᴴ * qwRg 1 1 1 = (2 : GaussianInt) • 1 ∧ (qwRg 1 1 1 0 0).norm = 1 ∧
    (qwRg 1 1 1 0 1).norm = 1 := by
  decide

theorem units_c1_11 : ∀ i : Fin 16, (qwKap 1 1 1 i).norm = 1 ∧ (qwAlp 1 1 1 i).norm = 1 ∧
    (qwBet 1 1 1 i = 1 ∨ qwBet 1 1 1 i = -1) := by
  decide

theorem map_c2_00 (j : Fin 32) : qwKtab 2 0 0 j = (qwGtab 2 0 0 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c2_00 : ∀ i : Fin 16, qwGtab 2 0 0 (Fin.castAdd 16 i) =
    qwKap 2 0 0 i • (Dg (qwAlp 2 0 0 i) * qwRg 2 0 0 * Dg (qwBet 2 0 0 i)) := by
  decide

theorem miss_c2_00 : ∀ i : Fin 16, (qwGtab 2 0 0 (Fin.natAdd 16 i))ᴴ * qwGtab 2 0 0 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c2_00 : (qwRg 2 0 0)ᴴ * qwRg 2 0 0 = (2 : GaussianInt) • 1 ∧ (qwRg 2 0 0 0 0).norm = 1 ∧
    (qwRg 2 0 0 0 1).norm = 1 := by
  decide

theorem units_c2_00 : ∀ i : Fin 16, (qwKap 2 0 0 i).norm = 1 ∧ (qwAlp 2 0 0 i).norm = 1 ∧
    (qwBet 2 0 0 i = 1 ∨ qwBet 2 0 0 i = -1) := by
  decide

theorem map_c2_01 (j : Fin 32) : qwKtab 2 0 1 j = (qwGtab 2 0 1 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c2_01 : ∀ i : Fin 16, qwGtab 2 0 1 (Fin.castAdd 16 i) =
    qwKap 2 0 1 i • (Dg (qwAlp 2 0 1 i) * qwRg 2 0 1 * Dg (qwBet 2 0 1 i)) := by
  decide

theorem miss_c2_01 : ∀ i : Fin 16, (qwGtab 2 0 1 (Fin.natAdd 16 i))ᴴ * qwGtab 2 0 1 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c2_01 : (qwRg 2 0 1)ᴴ * qwRg 2 0 1 = (2 : GaussianInt) • 1 ∧ (qwRg 2 0 1 0 0).norm = 1 ∧
    (qwRg 2 0 1 0 1).norm = 1 := by
  decide

theorem units_c2_01 : ∀ i : Fin 16, (qwKap 2 0 1 i).norm = 1 ∧ (qwAlp 2 0 1 i).norm = 1 ∧
    (qwBet 2 0 1 i = 1 ∨ qwBet 2 0 1 i = -1) := by
  decide

theorem map_c2_10 (j : Fin 32) : qwKtab 2 1 0 j = (qwGtab 2 1 0 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c2_10 : ∀ i : Fin 16, qwGtab 2 1 0 (Fin.castAdd 16 i) =
    qwKap 2 1 0 i • (Dg (qwAlp 2 1 0 i) * qwRg 2 1 0 * Dg (qwBet 2 1 0 i)) := by
  decide

theorem miss_c2_10 : ∀ i : Fin 16, (qwGtab 2 1 0 (Fin.natAdd 16 i))ᴴ * qwGtab 2 1 0 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c2_10 : (qwRg 2 1 0)ᴴ * qwRg 2 1 0 = (2 : GaussianInt) • 1 ∧ (qwRg 2 1 0 0 0).norm = 1 ∧
    (qwRg 2 1 0 0 1).norm = 1 := by
  decide

theorem units_c2_10 : ∀ i : Fin 16, (qwKap 2 1 0 i).norm = 1 ∧ (qwAlp 2 1 0 i).norm = 1 ∧
    (qwBet 2 1 0 i = 1 ∨ qwBet 2 1 0 i = -1) := by
  decide

theorem map_c2_11 (j : Fin 32) : qwKtab 2 1 1 j = (qwGtab 2 1 1 j).map GaussianInt.toComplex := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

theorem succ_c2_11 : ∀ i : Fin 16, qwGtab 2 1 1 (Fin.castAdd 16 i) =
    qwKap 2 1 1 i • (Dg (qwAlp 2 1 1 i) * qwRg 2 1 1 * Dg (qwBet 2 1 1 i)) := by
  decide

theorem miss_c2_11 : ∀ i : Fin 16, (qwGtab 2 1 1 (Fin.natAdd 16 i))ᴴ * qwGtab 2 1 1 (Fin.natAdd 16 i) = 1 := by
  decide

theorem R_c2_11 : (qwRg 2 1 1)ᴴ * qwRg 2 1 1 = (2 : GaussianInt) • 1 ∧ (qwRg 2 1 1 0 0).norm = 1 ∧
    (qwRg 2 1 1 0 1).norm = 1 := by
  decide

theorem units_c2_11 : ∀ i : Fin 16, (qwKap 2 1 1 i).norm = 1 ∧ (qwAlp 2 1 1 i).norm = 1 ∧
    (qwBet 2 1 1 i = 1 ∨ qwBet 2 1 1 i = -1) := by
  decide

/-! ## 3. At each of the twelve -/

/-- The facts at a class place, read on the complex table. -/
theorem fit_of (c : Fin 3) (x y : ℤ)
    (hmap : ∀ j, qwKtab c x y j = (qwGtab c x y j).map GaussianInt.toComplex)
    (hS : ∀ i : Fin 16, qwGtab c x y (Fin.castAdd 16 i) =
      qwKap c x y i • (Dg (qwAlp c x y i) * qwRg c x y * Dg (qwBet c x y i)))
    (hM : ∀ i : Fin 16, (qwGtab c x y (Fin.natAdd 16 i))ᴴ * qwGtab c x y (Fin.natAdd 16 i) = 1)
    (hR : (qwRg c x y)ᴴ * qwRg c x y = (2 : GaussianInt) • 1 ∧ (qwRg c x y 0 0).norm = 1 ∧ (qwRg c x y 0 1).norm = 1)
    (hU : ∀ i : Fin 16, (qwKap c x y i).norm = 1 ∧ (qwAlp c x y i).norm = 1 ∧ (qwBet c x y i = 1 ∨ qwBet c x y i = -1)) :
    ∃ (R : M2) (κ α β : Fin 16 → ℂ),
      (∀ i : Fin 16, qwKtab c x y (Fin.castAdd 16 i) = κ i • (D (α i) * R * D (β i))) ∧
      (∀ i, Complex.normSq (κ i) = 1) ∧ (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧
      (∀ i : Fin 16, (qwKtab c x y (Fin.natAdd 16 i))ᴴ * qwKtab c x y (Fin.natAdd 16 i) = 1) ∧
      Rᴴ * R = (2 : ℂ) • 1 ∧ Complex.normSq (R 0 0) = 1 ∧ Complex.normSq (R 0 1) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := class_facts_of _ _ _ _ _ hS hM hR hU
  exact ⟨(qwRg c x y).map GaussianInt.toComplex, fun i => GaussianInt.toComplex (qwKap c x y i),
    fun i => GaussianInt.toComplex (qwAlp c x y i), fun i => GaussianInt.toComplex (qwBet c x y i),
    fun i => by rw [hmap]; exact h1 i, fun i => (h6 i).1, fun i => norm_of_normSq' _ (h6 i).2.1,
    fun i => (h6 i).2.2, fun i => by rw [hmap]; exact h2 i, h3, h4, h5⟩

/-- At each of the twelve class places, the complex table has the quarter instrument's parts. -/
theorem qwKtab_fit (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    ∃ (R : M2) (κ α β : Fin 16 → ℂ),
      (∀ i : Fin 16, qwKtab c x y (Fin.castAdd 16 i) = κ i • (D (α i) * R * D (β i))) ∧
      (∀ i, Complex.normSq (κ i) = 1) ∧ (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧
      (∀ i : Fin 16, (qwKtab c x y (Fin.natAdd 16 i))ᴴ * qwKtab c x y (Fin.natAdd 16 i) = 1) ∧
      Rᴴ * R = (2 : ℂ) • 1 ∧ Complex.normSq (R 0 0) = 1 ∧ Complex.normSq (R 0 1) = 1 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact fit_of _ _ _ map_c0_00 succ_c0_00 miss_c0_00 R_c0_00 units_c0_00
  · exact fit_of _ _ _ map_c0_01 succ_c0_01 miss_c0_01 R_c0_01 units_c0_01
  · exact fit_of _ _ _ map_c0_10 succ_c0_10 miss_c0_10 R_c0_10 units_c0_10
  · exact fit_of _ _ _ map_c0_11 succ_c0_11 miss_c0_11 R_c0_11 units_c0_11
  · exact fit_of _ _ _ map_c1_00 succ_c1_00 miss_c1_00 R_c1_00 units_c1_00
  · exact fit_of _ _ _ map_c1_01 succ_c1_01 miss_c1_01 R_c1_01 units_c1_01
  · exact fit_of _ _ _ map_c1_10 succ_c1_10 miss_c1_10 R_c1_10 units_c1_10
  · exact fit_of _ _ _ map_c1_11 succ_c1_11 miss_c1_11 R_c1_11 units_c1_11
  · exact fit_of _ _ _ map_c2_00 succ_c2_00 miss_c2_00 R_c2_00 units_c2_00
  · exact fit_of _ _ _ map_c2_01 succ_c2_01 miss_c2_01 R_c2_01 units_c2_01
  · exact fit_of _ _ _ map_c2_10 succ_c2_10 miss_c2_10 R_c2_10 units_c2_10
  · exact fit_of _ _ _ map_c2_11 succ_c2_11 miss_c2_11 R_c2_11 units_c2_11

end APFOne.QuarterRaw
