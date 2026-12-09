/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_the_word_made_unit_is_three_times_the_hand_times_i_so_a_real_map_carrying_the_words_one_cell_over_sends_i_to_minus_i_under_the_checkerboard_and_to_i_under_the_tube_form
title: For three tables each its own adjoint, the six products in every order, signed by their order, are three times their hand times i. So a place's word-made unit is three times the hand of its three words times i, through any links. Every real algebra map that carries a place's three words to another place's three words sends i to the ratio of their hands times i. Under the checkerboard hands, from the origin to one cell over, it sends i to minus i; under the tube form, to i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 14:15 Pacific: "you are going to need to derive the
 answers you seek"; 15:03: "Proceed". NOTE pass 463, section 2. K4's clause 27, orientation-synchronized
 (Paper 5; rows 36 and 66): the embeddings send i to the one quarter turn. Record 135 (a): each place's unit
 from its own words. Row 497.
status: PROVED as stated, about the SUPPLIED world's own run of row 492 through the links named, read by the
 tables of row 497. Nothing is derived from the inputs.
statement: in words.
 1. For two by two complex tables A, B and C, each equal to its own adjoint, alt3 A B C is three times their hand
    times i, times the table one.
 2. Every table a place reads is its own adjoint.
 3. So a place's word-made unit is three times the hand of its three words times i, through any links.
 4. A real algebra map sends alt3 of three tables to alt3 of their images. So if it carries a place's three words
    to another place's three words, three times the first hand times its image of i is three times the second
    hand times i.
 5. Under the checkerboard hands, the word-made unit is minus six times i at the origin and six times i one cell
    along the second axis. Every real algebra map that carries the origin's three words to the three words one
    cell over sends i to minus i, and so not to i.
 6. Under the tube form, the word-made unit is minus six times i at the origin and one cell over. Every real
    algebra map that carries the origin's three words to the three words one cell over sends i to i, and the
    identity is one.
note: The reading. K4's clause 27 asks that two places be joined with i sent to the one quarter turn at both. With
 each place's unit made from its own words (record 135 (a)), and the two places matched by their words (record
 135 (b), every place alike), statement 5 says the checkerboard hands cannot meet it across a cell and statement
 6 says the tube form does. That reading is by hand, in NOTE pass 464. The three words are one fixed choice; a
 word read the other way round the square reverses every hand alike. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWordMadeUnitAtAPlaceTheThreeTablesMultipliedInEveryOrderEachWithItsOrdersSignAndTheQuarterTurnAsATable
import Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not
import Mathlib.LinearAlgebra.Complex.Module

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying

namespace APFOne.TheHandOfAPlace

/-! ### 1. Three tables multiplied in every order -/

theorem alt3_of_self_adjoint_tables (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A 1 0 = star (A 0 1)) (hA0 : (A 0 0).im = 0) (hA1 : (A 1 1).im = 0)
    (hB : B 1 0 = star (B 0 1)) (hB0 : (B 0 0).im = 0) (hB1 : (B 1 1).im = 0)
    (hC : C 1 0 = star (C 0 1)) (hC0 : (C 0 0).im = 0) (hC1 : (C 1 1).im = 0) :
    alt3 (tlR A) (tlR B) (tlR C) = (((3 * hand A B C : ℝ)) : ℂ) • iOne := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alt3, tlR, hand, iOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.one_apply, hA, hB, hC] <;>
    apply Complex.ext <;> simp [hA0, hA1, hB0, hB1, hC0, hC1] <;> ring

/-! ### 2. A place's word-made unit -/

theorem every_table_is_real_in_its_second_corner (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p q : V3)
    (s : Bool) : (table L l p q s 1 1).im = 0 := by
  simp only [table, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem the_word_made_unit_is_three_times_the_hand_times_i (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    wordUnit L p = (((3 * hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true)
      (table L [.tick 1, .tick 0, .tick 1, .tick 0] p p false) : ℝ)) : ℂ) • iOne := by
  obtain ⟨hA, hA0⟩ := every_table_is_its_own_adjoint L [] p p true
  obtain ⟨hB, hB0⟩ := every_table_is_its_own_adjoint L [.tick 0] p (ahead 0 p) true
  obtain ⟨hC, hC0⟩ := every_table_is_its_own_adjoint L [.tick 1, .tick 0, .tick 1, .tick 0] p p false
  exact alt3_of_self_adjoint_tables _ _ _ hA hA0 (every_table_is_real_in_its_second_corner _ _ _ _ _)
    hB hB0 (every_table_is_real_in_its_second_corner _ _ _ _ _)
    hC hC0 (every_table_is_real_in_its_second_corner _ _ _ _ _)

/-! ### 3. A real algebra map -/

theorem real_cast_smul_one (r : ℝ) :
    ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

theorem real_cast_smul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ((r : ℂ) • M) = r • M := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

theorem a_real_map_takes_alt3_to_alt3 (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A B C : Matrix (Fin 2) (Fin 2) ℂ) : φ (alt3 A B C) = alt3 (φ A) (φ B) (φ C) := by
  simp only [alt3, map_sub, map_add, map_mul]

theorem a_real_map_takes_the_part_off_one (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A A' : Matrix (Fin 2) (Fin 2) ℂ) (h : φ A = A') (htr : (A 0 0 + A 1 1).re = (A' 0 0 + A' 1 1).re) :
    φ (tlR A) = tlR A' := by
  simp only [tlR]
  rw [real_cast_smul_one, real_cast_smul_one, map_sub, map_smul, map_one, h, htr]

theorem a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A 1 0 = star (A 0 1)) (hA0 : (A 0 0).im = 0) (hA1 : (A 1 1).im = 0)
    (hB : B 1 0 = star (B 0 1)) (hB0 : (B 0 0).im = 0) (hB1 : (B 1 1).im = 0)
    (hC : C 1 0 = star (C 0 1)) (hC0 : (C 0 0).im = 0) (hC1 : (C 1 1).im = 0)
    (hA' : A' 1 0 = star (A' 0 1)) (hA'0 : (A' 0 0).im = 0) (hA'1 : (A' 1 1).im = 0)
    (hB' : B' 1 0 = star (B' 0 1)) (hB'0 : (B' 0 0).im = 0) (hB'1 : (B' 1 1).im = 0)
    (hC' : C' 1 0 = star (C' 0 1)) (hC'0 : (C' 0 0).im = 0) (hC'1 : (C' 1 1).im = 0)
    (φA : φ A = A') (φB : φ B = B') (φC : φ C = C')
    (tA : (A 0 0 + A 1 1).re = (A' 0 0 + A' 1 1).re) (tB : (B 0 0 + B 1 1).re = (B' 0 0 + B' 1 1).re)
    (tC : (C 0 0 + C 1 1).re = (C' 0 0 + C' 1 1).re) :
    (3 * hand A B C) • φ iOne = (3 * hand A' B' C') • iOne := by
  have e := congrArg φ (alt3_of_self_adjoint_tables A B C hA hA0 hA1 hB hB0 hB1 hC hC0 hC1)
  rw [a_real_map_takes_alt3_to_alt3, a_real_map_takes_the_part_off_one φ A A' φA tA,
    a_real_map_takes_the_part_off_one φ B B' φB tB, a_real_map_takes_the_part_off_one φ C C' φC tC,
    alt3_of_self_adjoint_tables A' B' C' hA' hA'0 hA'1 hB' hB'0 hB'1 hC' hC'0 hC'1, real_cast_smul,
    real_cast_smul, map_smul] at e
  exact e.symm

theorem i_is_not_its_reverse : iOne ≠ -iOne := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [iOne] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-! ### 4. The checkerboard hands and the tube form -/

theorem table_cell_entries (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) :
    (table cbLinks l (shiftV p cellY) (shiftV q cellY) s 0 0 + table cbLinks l (shiftV p cellY) (shiftV q cellY) s 1 1).re =
      (table cbLinks l p q s 0 0 + table cbLinks l p q s 1 1).re := by
  rw [under_the_checkerboard_hands_every_table_one_cell_over_is_the_conjugate_with_its_off_corners_reversed l hl]
  simp [Matrix.of_apply, sg]

theorem under_the_checkerboard_hands_the_word_made_unit_is_minus_six_i_at_the_origin :
    wordUnit cbLinks ⟨0, 0, 0⟩ = ((-6 : ℝ) : ℂ) • iOne := by
  rw [the_word_made_unit_is_three_times_the_hand_times_i,
    under_the_checkerboard_hands_the_three_have_hand_minus_two_at_the_origin]
  norm_num

theorem ahead_zero_cell : ahead 0 (shiftV ⟨0, 0, 0⟩ cellY) = shiftV (ahead 0 ⟨0, 0, 0⟩) cellY := by
  rw [ahead_shift]

theorem under_the_checkerboard_hands_the_word_made_unit_is_six_i_one_cell_over :
    wordUnit cbLinks (shiftV ⟨0, 0, 0⟩ cellY) = ((6 : ℝ) : ℂ) • iOne := by
  rw [the_word_made_unit_is_three_times_the_hand_times_i, ahead_zero_cell,
    under_the_checkerboard_hands_the_three_have_hand_two_one_cell_over]
  norm_num

theorem under_the_tube_form_the_word_made_unit_is_minus_six_i_at_the_origin_and_one_cell_over :
    wordUnit tubeLinks ⟨0, 0, 0⟩ = ((-6 : ℝ) : ℂ) • iOne ∧
      wordUnit tubeLinks (shiftV ⟨0, 0, 0⟩ cellY) = ((-6 : ℝ) : ℂ) • iOne := by
  obtain ⟨h0, h1⟩ := under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over
  constructor
  · rw [the_word_made_unit_is_three_times_the_hand_times_i, h0]; norm_num
  · rw [the_word_made_unit_is_three_times_the_hand_times_i, ahead_zero_cell, h1]; norm_num

theorem under_the_checkerboard_hands_every_real_map_carrying_the_origins_words_one_cell_over_sends_i_to_its_reverse
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table cbLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) =
      table cbLinks [] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) true)
    (hY : φ (table cbLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
      table cbLinks [.tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV (ahead 0 ⟨0, 0, 0⟩) cellY) true)
    (hE : φ (table cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
      table cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false) :
    φ iOne = -iOne := by
  have T := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_its_own_adjoint cbLinks l ⟨0, 0, 0⟩ q s
  have T' := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_its_own_adjoint cbLinks l (shiftV ⟨0, 0, 0⟩ cellY) q s
  have R := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_real_in_its_second_corner cbLinks l ⟨0, 0, 0⟩ q s
  have R' := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_real_in_its_second_corner cbLinks l (shiftV ⟨0, 0, 0⟩ cellY) q s
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T [] _ _).1 (T [] _ _).2 (R [] _ _) (T [.tick 0] _ _).1 (T [.tick 0] _ _).2 (R [.tick 0] _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _)
    (T' [] _ _).1 (T' [] _ _).2 (R' [] _ _) (T' [.tick 0] _ _).1 (T' [.tick 0] _ _).2 (R' [.tick 0] _ _)
    (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1 (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2
    (R' [.tick 1, .tick 0, .tick 1, .tick 0] _ _)
    hZ hY hE (table_cell_entries [] moveless_nil _ _ _).symm (table_cell_entries [.tick 0] moveless_one_tick _ _ _).symm
    (table_cell_entries _ moveless_four_ticks _ _ _).symm
  rw [under_the_checkerboard_hands_the_three_have_hand_minus_two_at_the_origin,
    under_the_checkerboard_hands_the_three_have_hand_two_one_cell_over] at e
  have e2 := congrArg (fun M => (-1 / 6 : ℝ) • M) e
  simp only [smul_smul] at e2
  norm_num at e2
  rw [e2]

theorem under_the_checkerboard_hands_no_real_map_carrying_the_origins_words_one_cell_over_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table cbLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) =
      table cbLinks [] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) true)
    (hY : φ (table cbLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
      table cbLinks [.tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV (ahead 0 ⟨0, 0, 0⟩) cellY) true)
    (hE : φ (table cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
      table cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false) :
    φ iOne ≠ iOne := by
  rw [under_the_checkerboard_hands_every_real_map_carrying_the_origins_words_one_cell_over_sends_i_to_its_reverse
    φ hZ hY hE]
  intro h
  exact i_is_not_its_reverse h.symm

theorem under_the_tube_form_every_real_map_carrying_the_origins_words_one_cell_over_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) =
      table tubeLinks [] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) true)
    (hY : φ (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
      table tubeLinks [.tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV (ahead 0 ⟨0, 0, 0⟩) cellY) true)
    (hE : φ (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false) :
    φ iOne = iOne := by
  have T := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l ⟨0, 0, 0⟩ q s
  have T' := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_its_own_adjoint tubeLinks l (shiftV ⟨0, 0, 0⟩ cellY) q s
  have R := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_real_in_its_second_corner tubeLinks l ⟨0, 0, 0⟩ q s
  have R' := fun (l : List WorldStep) (q : V3) (s : Bool) =>
    every_table_is_real_in_its_second_corner tubeLinks l (shiftV ⟨0, 0, 0⟩ cellY) q s
  have tr : ∀ (l : List WorldStep), Moveless l → ∀ q s,
      (table tubeLinks l ⟨0, 0, 0⟩ q s 0 0 + table tubeLinks l ⟨0, 0, 0⟩ q s 1 1).re =
        (table tubeLinks l (shiftV ⟨0, 0, 0⟩ cellY) (shiftV q cellY) s 0 0 +
          table tubeLinks l (shiftV ⟨0, 0, 0⟩ cellY) (shiftV q cellY) s 1 1).re := by
    intro l hl q s
    rw [under_the_tube_form_every_table_one_cell_over_is_the_table_here l hl]
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T [] _ _).1 (T [] _ _).2 (R [] _ _) (T [.tick 0] _ _).1 (T [.tick 0] _ _).2 (R [.tick 0] _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _)
    (T' [] _ _).1 (T' [] _ _).2 (R' [] _ _) (T' [.tick 0] _ _).1 (T' [.tick 0] _ _).2 (R' [.tick 0] _ _)
    (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).1 (T' [.tick 1, .tick 0, .tick 1, .tick 0] _ _).2
    (R' [.tick 1, .tick 0, .tick 1, .tick 0] _ _)
    hZ hY hE (tr [] moveless_nil _ _) (tr [.tick 0] moveless_one_tick _ _) (tr _ moveless_four_ticks _ _)
  obtain ⟨h0, h1⟩ := under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over
  rw [h0, h1] at e
  have e2 := congrArg (fun M => (-1 / 6 : ℝ) • M) e
  simp only [smul_smul] at e2
  norm_num at e2
  exact e2

theorem under_the_tube_form_the_identity_carries_the_origins_words_one_cell_over_and_keeps_i :
    (AlgHom.id ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) =
        table tubeLinks [] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) true ∧
      (AlgHom.id ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
        table tubeLinks [.tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV (ahead 0 ⟨0, 0, 0⟩) cellY) true ∧
      (AlgHom.id ℝ (Matrix (Fin 2) (Fin 2) ℂ))
          (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false ∧
      (AlgHom.id ℝ (Matrix (Fin 2) (Fin 2) ℂ)) iOne = iOne := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> rw [AlgHom.id_apply, under_the_tube_form_every_table_one_cell_over_is_the_table_here]
  · exact moveless_nil
  · exact moveless_one_tick
  · exact moveless_four_ticks

end APFOne.TheHandOfAPlace
