/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_at_every_situation_either_way_carrying_the_one_worlds_clean_gadget_and_x_reading_have_the_turns_and_readings_shapes_and_with_a_quarter_instrument_give_the_effect_and_state_parts
title: The assembly, for the gadget and the x-reading. At every situation, whichever way carries, the partner's coin
 from the world's own word, moved from its class to the place, has what each instrument needs; the world's clean
 gadget is the raw clean gadget and has the turn's shape, and the world's x-reading is the raw x-reading and has the
 reading's shape; so with a third instrument of the quarter turn's shape at every situation, the fragment of steered
 trees at every situation has a sound representation meeting the effect and state parts of the closure reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:49 Pacific: "Proceed". This seat's MSG_238 (12:45): "Mine next: the
 assembly Def (S, A, the coins at each situation through the symmetry), then the theorem that turns the 12:19 main
 result into the one world's, with your quarter entry". The builder's MSG_237 (12:20). The builder's twelve coins and
 their freeness (pass 293, row 141); this seat's tube symmetry (row 146), x-reading (row 148), raw instruments (12:45),
 ways exchanged and the join (12:19). The Def drawn with this file.
status: PROVED, from the Def drawn with this file and the files named; the quarter instrument is a hypothesis.
statement: in words.
 1. (coin_moved, gadgetCoin_turned, readCoin_turned) A word of ticks from a start moved by p's shift, read at p, is
    the word from the start read at p's class place turned by a count of quarter turns.
 2. (gClass_xyz, rClass_xyz) The twenty-four class coins are the values found in rows 141 and 148.
 3. (gadgetCoin_fit, readCoin_fit) At every place and from every context, the gadget's partner coin has parts not
    nought, of one norm, whose ratio is not a root of unity; the x-reading's has parts of norm one, and the first's
    conjugate times the second is real or imaginary. A turn keeps both (fitG_turn, fitR_turn); the freeness passes
    from the gaussian integers to the complex numbers (value_fitG).
 4. (gadgetRawSecond_eq, xreadRawSecond_eq, worldGadget_eq, worldXread_eq) With the second way carrying, the first
    way as partner, the runs are the first-carrying runs with the ways exchanged, and the branch maps read on the
    second way's parts are the same; so at every situation the world's instruments are the raw ones.
 5. (gadget_turn_shape, xread_reading_shape) Scaled by one over the square root of twice the partner's weight, the
    gadget has the turn's shape with a first branch of weight a quarter whose turn never comes back; scaled by one
    over the square root of eight, the x-reading has the reading's shape, its axis v the first part's conjugate times
    the second, each branch's reading v or minus v.
 6. (the main theorem) For any q > 0 and any family Q of raw instruments summing to one with the quarter turn's shape
    and success weight at least q at every situation, there are instruments at every situation whose operators and
    next situations are exactly the world's gadget, the world's x-reading and Q, and at every situation the fragment
    of steered trees of them has a sound representation of rank two whose effects come as near as one likes to every
    positive contraction and whose states to every density matrix.
note: The quarter instrument is the builder's (MSG_237); until it lands it stands here as Q with its shape assumed.
 The partner's start, and its starting in the carrier's context, are choices under call 69 (ii), as the Def says. The
 measurement part of the closure reading is not typed here. Read back here: the builder's coin files and this seat's
 named files, built in this tree. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOneWorldsCleanGadgetAndXReadingAtEverySituationThePartnersCoinThereFromTheWorldsOwnWordsMovedFromItsClassAndTheScales
import Theorems.Thm_APFSib_the_one_worlds_raw_clean_gadget_and_x_reading_their_branch_maps_from_the_worlds_runs_sum_to_one_once_scaled_and_each_branch_has_the_turns_or_the_readings_shape
import Theorems.Thm_APFSib_under_the_tube_form_a_move_by_two_along_the_first_axis_is_a_turn_by_the_count_of_row_pairs_so_an_instrument_moved_by_an_even_step_turns_each_branch_by_a_unit_and_effects_agree
import Theorems.Thm_APFSib_under_the_tube_form_a_move_by_an_even_step_is_a_turn_at_each_place_so_at_every_place_four_effects_and_their_products_tell_every_state_apart
import Theorems.Thm_APFOne_under_the_tube_form_from_each_context_at_each_class_of_place_a_word_of_ticks_from_a_unit_number_leaves_an_irrational_balanced_coin
import Theorems.Thm_APFSib_the_x_reading_every_branch_through_any_links_rank_one_with_its_post_vector_a_quarter_coin_at_every_class_from_every_context_and_each_branch_reads_along_one_axis
import Theorems.Thm_APFSib_the_join_for_instruments_of_the_three_shapes_the_fragment_of_steered_trees_at_a_situation_has_a_sound_representation_whose_effects_and_states_meet_the_closure_reading
set_option autoImplicit false
open Matrix APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.Steering APFSib.WorldInst

namespace APFSib.WorldJoin
open APFBridge

/-! ## 1. The coin at a place is its class's coin turned -/

theorem noMake_ticks (ks : List (Fin 3)) : APFBridge.NoMake (ks.map APFOne.Mirror.OneStep.tick) := by
  intro st hst q s h
  subst h
  simp at hst

theorem shift_even (p : V3) : (shiftOf p).x % 2 = 0 ∧ (shiftOf p).y % 2 = 0 := by
  simp only [shiftOf, APFOne.TubeForm.vsub, APFOne.TubeForm.classOf]
  omega

theorem coin_moved (ks : List (Fin 3)) (st : V3) (e : Num4) (p : V3) :
    ∃ n : ZMod 4, APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks (ks.map APFOne.Mirror.OneStep.tick)
        (onlyAt (APFOne.TubeForm.vadd st (shiftOf p)) e) p =
      iPow n (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks (ks.map APFOne.Mirror.OneStep.tick)
        (onlyAt st e) (APFOne.TubeForm.classOf p)) := by
  obtain ⟨hx, hy⟩ := shift_even p
  have h := APFSib.TubeSymmetry.a_moved_word_from_a_moved_place_is_turned_by_the_gap_of_the_count (shiftOf p) hx hy
    (ks.map APFOne.Mirror.OneStep.tick) st (APFOne.TubeForm.classOf p) e
  rw [APFSib.CountEverywhere.moveWord_of_noMake _ _ (noMake_ticks ks),
    show APFOne.TubeForm.vadd (APFOne.TubeForm.classOf p) (shiftOf p) = p from APFOne.TubeForm.vadd_vsub_self p _] at h
  exact ⟨_, h⟩

theorem gadgetCoin_turned (c : Fin 3) (p : V3) : ∃ n : ZMod 4, gadgetCoin c p = iPow n (gClass c (p.x % 2) (p.y % 2)) :=
  coin_moved _ _ _ p

theorem readCoin_turned (c : Fin 3) (p : V3) : ∃ n : ZMod 4, readCoin c p = iPow n (rClass c (p.x % 2) (p.y % 2)) :=
  coin_moved _ _ _ p

/-! ## 2. The coins at the class places -/

theorem gClass_000 : gClass 0 0 0 = ⟨-2, -1, 1, 2⟩ := APFOne.Coins.coin_c0_000
theorem gClass_010 : gClass 0 1 0 = ⟨-2, 1, 1, -2⟩ := APFOne.Coins.coin_c0_100
theorem gClass_001 : gClass 0 0 1 = ⟨-2, -1, 1, 2⟩ := APFOne.Coins.coin_c0_010
theorem gClass_011 : gClass 0 1 1 = ⟨2, -1, -1, 2⟩ := APFOne.Coins.coin_c0_110
theorem gClass_100 : gClass 1 0 0 = ⟨3, -1, -1, 3⟩ := APFOne.Coins.coin_c1_000
theorem gClass_110 : gClass 1 1 0 = ⟨-1, -3, 3, 1⟩ := APFOne.Coins.coin_c1_100
theorem gClass_101 : gClass 1 0 1 = ⟨1, -3, -3, 1⟩ := APFOne.Coins.coin_c1_010
theorem gClass_111 : gClass 1 1 1 = ⟨3, 1, -1, -3⟩ := APFOne.Coins.coin_c1_110
theorem gClass_200 : gClass 2 0 0 = ⟨-2, 1, -1, 2⟩ := APFOne.Coins.coin_c2_000
theorem gClass_210 : gClass 2 1 0 = ⟨-1, -2, -2, -1⟩ := APFOne.Coins.coin_c2_100
theorem gClass_201 : gClass 2 0 1 = ⟨-2, -1, -1, -2⟩ := APFOne.Coins.coin_c2_010
theorem gClass_211 : gClass 2 1 1 = ⟨-2, -1, -1, -2⟩ := APFOne.Coins.coin_c2_110

theorem rClass_000 : rClass 0 0 0 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c0_000
theorem rClass_010 : rClass 0 1 0 = ⟨0, 1, 0, -1⟩ := APFSib.XReading.quarter_coin_c0_100
theorem rClass_001 : rClass 0 0 1 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c0_010
theorem rClass_011 : rClass 0 1 1 = ⟨-1, 0, 1, 0⟩ := APFSib.XReading.quarter_coin_c0_110
theorem rClass_100 : rClass 1 0 0 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c1_000
theorem rClass_110 : rClass 1 1 0 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c1_100
theorem rClass_101 : rClass 1 0 1 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c1_010
theorem rClass_111 : rClass 1 1 1 = ⟨-1, 0, 0, 1⟩ := APFSib.XReading.quarter_coin_c1_110
theorem rClass_200 : rClass 2 0 0 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c2_000
theorem rClass_210 : rClass 2 1 0 = ⟨0, 1, 1, 0⟩ := APFSib.XReading.quarter_coin_c2_100
theorem rClass_201 : rClass 2 0 1 = ⟨0, 1, 0, 1⟩ := APFSib.XReading.quarter_coin_c2_010
theorem rClass_211 : rClass 2 1 1 = ⟨0, 1, 0, 1⟩ := APFSib.XReading.quarter_coin_c2_110


/-! ## 3. What the coins carry -/

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp

theorem tc_eq (a b : ℤ) : GaussianInt.toComplex ⟨a, b⟩ = (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> simp [GaussianInt.toComplex_def]

/-- A coin of integers whose parts have one positive norm, and the ratio of whose parts is not a root of unity in the
gaussian integers, has the same in the complex numbers. -/
theorem value_fitG (a b c d : ℤ) (hn : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (hpos : 0 < a ^ 2 + b ^ 2)
    (hG : ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨c, d⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨a, b⟩ : GaussianInt) ^ n) :
    cpart true (⟨a, b, c, d⟩ : Num4) ≠ 0 ∧ cpart false (⟨a, b, c, d⟩ : Num4) ≠ 0 ∧
      Complex.normSq (cpart true (⟨a, b, c, d⟩ : Num4)) = Complex.normSq (cpart false (⟨a, b, c, d⟩ : Num4)) ∧
      ∀ n : ℕ, 0 < n → ∀ m : ℕ,
        (cpart false (⟨a, b, c, d⟩ : Num4)) ^ n ≠ Complex.I ^ m * (cpart true (⟨a, b, c, d⟩ : Num4)) ^ n := by
  have hA : Complex.normSq (cpart true (⟨a, b, c, d⟩ : Num4)) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
    simp only [cpart, Complex.normSq_apply]; push_cast; ring
  have hB : Complex.normSq (cpart false (⟨a, b, c, d⟩ : Num4)) = ((c ^ 2 + d ^ 2 : ℤ) : ℝ) := by
    simp only [cpart, Complex.normSq_apply]; push_cast; ring
  have hposR : (0 : ℝ) < ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by exact_mod_cast hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [← Complex.normSq_eq_zero, hA] at h; linarith
  · intro h; rw [← Complex.normSq_eq_zero, hB, ← hn] at h; linarith
  · rw [hA, hB, hn]
  · intro n hn0 m h
    apply hG n hn0 m
    apply GaussianInt.toComplex_injective
    rw [map_pow, map_mul, map_pow, map_pow, tc_eq, tc_eq, tc_eq,
      show (⟨((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)⟩ : ℂ) = Complex.I from Complex.ext (by simp) (by simp)]
    exact h

/-- The gadget's coin at every class place: parts not nought, of one norm, their ratio not a root of unity. -/
theorem gClass_fit (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    cpart true (gClass c x y) ≠ 0 ∧ cpart false (gClass c x y) ≠ 0 ∧
      Complex.normSq (cpart true (gClass c x y)) = Complex.normSq (cpart false (gClass c x y)) ∧
      ∀ n : ℕ, 0 < n → ∀ m : ℕ, (cpart false (gClass c x y)) ^ n ≠ Complex.I ^ m * (cpart true (gClass c x y)) ^ n := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [gClass_000]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c0_000_free.2 n hn m).2
  · rw [gClass_001]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c0_010_free.2 n hn m).2
  · rw [gClass_010]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c0_100_free.2 n hn m).2
  · rw [gClass_011]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c0_110_free.2 n hn m).2
  · rw [gClass_100]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c1_000_free.2 n hn m).2
  · rw [gClass_101]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c1_010_free.2 n hn m).2
  · rw [gClass_110]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c1_100_free.2 n hn m).2
  · rw [gClass_111]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c1_110_free.2 n hn m).2
  · rw [gClass_200]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c2_000_free.2 n hn m).2
  · rw [gClass_201]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c2_010_free.2 n hn m).2
  · rw [gClass_210]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c2_100_free.2 n hn m).2
  · rw [gClass_211]; exact value_fitG _ _ _ _ (by norm_num) (by norm_num) fun n hn m => (APFOne.Coins.coin_c2_110_free.2 n hn m).2


/-- A quarter coin of integers: parts of norm one, and the product of the first's conjugate with the second either
real or imaginary. -/
theorem value_fitR (a b c d : ℤ) (hA : a ^ 2 + b ^ 2 = 1) (hB : c ^ 2 + d ^ 2 = 1) (hv : a * d - b * c = 0 ∨ a * c + b * d = 0) :
    Complex.normSq (cpart true (⟨a, b, c, d⟩ : Num4)) = 1 ∧ Complex.normSq (cpart false (⟨a, b, c, d⟩ : Num4)) = 1 ∧
      (star (star (cpart true (⟨a, b, c, d⟩ : Num4)) * cpart false (⟨a, b, c, d⟩ : Num4)) =
          star (cpart true (⟨a, b, c, d⟩ : Num4)) * cpart false (⟨a, b, c, d⟩ : Num4) ∨
        star (star (cpart true (⟨a, b, c, d⟩ : Num4)) * cpart false (⟨a, b, c, d⟩ : Num4)) =
          -(star (cpart true (⟨a, b, c, d⟩ : Num4)) * cpart false (⟨a, b, c, d⟩ : Num4))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cpart, Complex.normSq_apply]; exact_mod_cast (by nlinarith [hA] : a * a + b * b = 1)
  · simp only [cpart, Complex.normSq_apply]; exact_mod_cast (by nlinarith [hB] : c * c + d * d = 1)
  · rcases hv with hv | hv
    · left
      apply Complex.ext
      · simp [cpart]
      · simp only [cpart, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im]
        have : ((a : ℝ) * d - b * c) = 0 := by exact_mod_cast hv
        linarith
    · right
      apply Complex.ext
      · simp only [cpart, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.neg_re]
        have : ((a : ℝ) * c + b * d) = 0 := by exact_mod_cast hv
        linarith
      · simp [cpart]
        ring

/-- The x-reading's coin at every class place: parts of norm one, the product of the first's conjugate with the
second real or imaginary. -/
theorem rClass_fit (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    Complex.normSq (cpart true (rClass c x y)) = 1 ∧ Complex.normSq (cpart false (rClass c x y)) = 1 ∧
      (star (star (cpart true (rClass c x y)) * cpart false (rClass c x y)) =
          star (cpart true (rClass c x y)) * cpart false (rClass c x y) ∨
        star (star (cpart true (rClass c x y)) * cpart false (rClass c x y)) =
          -(star (cpart true (rClass c x y)) * cpart false (rClass c x y))) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [rClass_000]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_001]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_010]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_011]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_100]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_101]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_110]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_111]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_200]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_201]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_210]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [rClass_211]; exact value_fitR _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem cpart_turn (s : Bool) (n : ZMod 4) (X : Num4) : cpart s (iPow n X) = Complex.I ^ n.val * cpart s X :=
  APFSib.Invisible.cpart_iPow s n X

theorem star_I_pow_mul (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [Complex.star_def, map_pow, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]

/-- A turn keeps what the gadget's coin carries. -/
theorem fitG_turn (n : ZMod 4) (X : Num4) (hA : cpart true X ≠ 0) (hB : cpart false X ≠ 0)
    (hAB : Complex.normSq (cpart true X) = Complex.normSq (cpart false X))
    (hfree : ∀ k : ℕ, 0 < k → ∀ m : ℕ, (cpart false X) ^ k ≠ Complex.I ^ m * (cpart true X) ^ k) :
    cpart true (iPow n X) ≠ 0 ∧ cpart false (iPow n X) ≠ 0 ∧
      Complex.normSq (cpart true (iPow n X)) = Complex.normSq (cpart false (iPow n X)) ∧
      ∀ k : ℕ, 0 < k → ∀ m : ℕ, (cpart false (iPow n X)) ^ k ≠ Complex.I ^ m * (cpart true (iPow n X)) ^ k := by
  have hI : Complex.I ^ n.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  simp only [cpart_turn]
  refine ⟨mul_ne_zero hI hA, mul_ne_zero hI hB, by rw [Complex.normSq_mul, Complex.normSq_mul, hAB], ?_⟩
  intro k hk m h
  apply hfree k hk m
  have hIk : (Complex.I ^ n.val) ^ k ≠ 0 := pow_ne_zero _ hI
  apply mul_left_cancel₀ hIk
  rw [mul_pow, mul_pow] at h
  rw [h]
  ring

/-- A turn keeps what the x-reading's coin carries. -/
theorem fitR_turn (n : ZMod 4) (X : Num4) (hA : Complex.normSq (cpart true X) = 1)
    (hB : Complex.normSq (cpart false X) = 1)
    (hv : star (star (cpart true X) * cpart false X) = star (cpart true X) * cpart false X ∨
      star (star (cpart true X) * cpart false X) = -(star (cpart true X) * cpart false X)) :
    Complex.normSq (cpart true (iPow n X)) = 1 ∧ Complex.normSq (cpart false (iPow n X)) = 1 ∧
      (star (star (cpart true (iPow n X)) * cpart false (iPow n X)) =
          star (cpart true (iPow n X)) * cpart false (iPow n X) ∨
        star (star (cpart true (iPow n X)) * cpart false (iPow n X)) =
          -(star (cpart true (iPow n X)) * cpart false (iPow n X))) := by
  have hv' : star (cpart true (iPow n X)) * cpart false (iPow n X) = star (cpart true X) * cpart false X := by
    rw [cpart_turn, cpart_turn, star_mul', show star (Complex.I ^ n.val) * star (cpart true X) *
      (Complex.I ^ n.val * cpart false X) = (star (Complex.I ^ n.val) * Complex.I ^ n.val) *
        (star (cpart true X) * cpart false X) by ring, star_I_pow_mul, one_mul]
  rw [hv', cpart_turn, cpart_turn, Complex.normSq_mul, Complex.normSq_mul, APFSib.WorldInst.normSq_I_pow, hA, hB]
  exact ⟨one_mul 1, one_mul 1, hv⟩

/-- At every place and from every context, the gadget's partner coin has parts not nought and of one norm, and their
ratio is not a root of unity. -/
theorem gadgetCoin_fit (c : Fin 3) (p : V3) :
    cpart true (gadgetCoin c p) ≠ 0 ∧ cpart false (gadgetCoin c p) ≠ 0 ∧
      Complex.normSq (cpart true (gadgetCoin c p)) = Complex.normSq (cpart false (gadgetCoin c p)) ∧
      ∀ k : ℕ, 0 < k → ∀ m : ℕ, (cpart false (gadgetCoin c p)) ^ k ≠ Complex.I ^ m * (cpart true (gadgetCoin c p)) ^ k := by
  obtain ⟨n, hn⟩ := gadgetCoin_turned c p
  obtain ⟨hA, hB, hAB, hfree⟩ := gClass_fit c (p.x % 2) (p.y % 2) (Int.emod_two_eq_zero_or_one _)
    (Int.emod_two_eq_zero_or_one _)
  rw [hn]
  exact fitG_turn n _ hA hB hAB hfree

/-- At every place and from every context, the x-reading's partner coin has parts of norm one, and the product of the
first's conjugate with the second is real or imaginary. -/
theorem readCoin_fit (c : Fin 3) (p : V3) :
    Complex.normSq (cpart true (readCoin c p)) = 1 ∧ Complex.normSq (cpart false (readCoin c p)) = 1 ∧
      (star (star (cpart true (readCoin c p)) * cpart false (readCoin c p)) =
          star (cpart true (readCoin c p)) * cpart false (readCoin c p) ∨
        star (star (cpart true (readCoin c p)) * cpart false (readCoin c p)) =
          -(star (cpart true (readCoin c p)) * cpart false (readCoin c p))) := by
  obtain ⟨n, hn⟩ := readCoin_turned c p
  obtain ⟨hA, hB, hv⟩ := rClass_fit c (p.x % 2) (p.y % 2) (Int.emod_two_eq_zero_or_one _)
    (Int.emod_two_eq_zero_or_one _)
  rw [hn]
  exact fitR_turn n _ hA hB hv


/-! ## 4. With the second way carrying, the same instruments -/

theorem sel_cpart_swap (a b : Bool) (J : APFPaper6.TwoWays.Joint2) :
    cpart a (if b then (APFPaper6.TwoWaysGrid.swapJ J).1 else (APFPaper6.TwoWaysGrid.swapJ J).2) =
      cpart b (if a then J.1 else J.2) := by
  obtain ⟨⟨r1, x1, y1, z1⟩, ⟨r2, x2, y2, z2⟩⟩ := J
  cases a <;> cases b <;> rfl

/-- Read on the second way's parts, the run with the ways exchanged gives the branch map of the run. -/
theorem branchMapSecond_swap (run : Num4 → APFPaper6.TwoWaysGrid.JField) (qp qc : V3) (s1 : Bool) :
    branchMapSecond (fun e a b => APFPaper6.TwoWaysGrid.swapJ (run e b a)) qp qc s1 = branchMap run qc qp s1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact sel_cpart_swap true s1 _
  · exact sel_cpart_swap true s1 _
  · exact sel_cpart_swap false s1 _
  · exact sel_cpart_swap false s1 _

/-- The gadget's run with the first way as partner is its run with the ways exchanged. -/
theorem gadgetRunSecond_swap (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (u : Bool) :
    gadgetRunSecond k l p w u = fun v a b => APFPaper6.TwoWaysGrid.swapJ (gadgetRun k l p w u v b a) := by
  funext v
  unfold gadgetRunSecond gadgetRun
  rw [← APFSib.WaysExchanged.pairF_swap (onlyAt p v) (onlyAt p w), APFSib.WaysExchanged.madePair_swap,
    APFSib.WaysExchanged.tickFirst_swap]

/-- The x-reading's run with the first way as partner is its run with the ways exchanged. -/
theorem xreadRunSecond_swap (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3) (w : Num4)
    (u : Bool) :
    xreadRunSecond k1 l1 k2 l2 p w u = fun v a b => APFPaper6.TwoWaysGrid.swapJ (xreadRun k1 l1 k2 l2 p w u v b a) := by
  funext v
  unfold xreadRunSecond xreadRun
  rw [← APFSib.WaysExchanged.pairF_swap (onlyAt p v) (onlyAt p w), APFSib.WaysExchanged.madePair_swap,
    APFSib.WaysExchanged.tickSecond_swap, APFSib.WaysExchanged.tickFirst_swap]

/-- The clean gadget with the second way carrying is the clean gadget. -/
theorem gadgetRawSecond_eq {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S) :
    gadgetRawSecond k l p w r s = gadgetRaw k l p w r s := by
  unfold gadgetRawSecond gadgetRaw
  rw [gadgetRunSecond_swap, gadgetRunSecond_swap]
  simp only [branchMapSecond_swap]

/-- The x-reading with the second way carrying is the x-reading. -/
theorem xreadRawSecond_eq {S : Type} (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3)
    (w : Num4) (r : ℂ) (nxt : V3 → S) :
    xreadRawSecond k1 l1 k2 l2 p w r nxt = xreadRaw k1 l1 k2 l2 p w r nxt := by
  unfold xreadRawSecond xreadRaw
  rw [xreadRunSecond_swap, xreadRunSecond_swap]
  simp only [branchMapSecond_swap]

/-- At every situation, whichever way carries, the world's clean gadget is the raw clean gadget. -/
theorem worldGadget_eq (s : Sit) :
    worldGadget s = gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2
      (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s := by
  unfold worldGadget
  split_ifs
  · rfl
  · exact gadgetRawSecond_eq _ _ _ _ _ _

/-- At every situation, whichever way carries, the world's x-reading is the raw x-reading. -/
theorem worldXread_eq (s : Sit) :
    worldXread s = xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
      (fun q => (s.1, s.2.1 + 1, q)) := by
  unfold worldXread
  split_ifs
  · rfl
  · exact xreadRawSecond_eq _ _ _ _ _ _ _ _


/-! ## 5. The scales, and the shapes at every situation -/

theorem normSq_scale (T : ℝ) (hT : 0 < T) : Complex.normSq (scale T) * T = 1 := by
  unfold scale
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hT.le, inv_mul_cancel₀ hT.ne']

theorem gTotal_pos (s : Sit) : 0 < gTotal s := by
  have h := Complex.normSq_pos.mpr (gadgetCoin_fit s.2.1 s.2.2).1
  have h2 := Complex.normSq_nonneg (cpart false (gadgetCoin s.2.1 s.2.2))
  unfold gTotal
  linarith

/-- The clean gadget, with a partner coin whose parts are not nought and of one norm with a ratio not a root of unity,
scaled to sum to one, has the turn's shape: branches ending where they began, weights summing to one, unit turns, and
a first branch of weight a quarter whose turn never comes back. -/
theorem gadget_turn_shape {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S)
    (hA : cpart true w ≠ 0) (hB : cpart false w ≠ 0)
    (hAB : Complex.normSq (cpart true w) = Complex.normSq (cpart false w))
    (hfree : ∀ n : ℕ, 0 < n → ∀ m : ℕ, (cpart false w) ^ n ≠ Complex.I ^ m * (cpart true w) ^ n)
    (hr : Complex.normSq r * (2 * (Complex.normSq (cpart true w) + Complex.normSq (cpart false w))) = 1) :
    ∃ (wt : Fin 4 → ℝ) (u : Fin 4 → ℂ) (j0 : Fin 4),
      (∀ j, (gadgetRaw k l p w r s).next j = s) ∧ (∀ j, 0 ≤ wt j) ∧ ∑ j, wt j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧
      0 < wt j0 ∧ wt j0 < 1 ∧ (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j F, ((gadgetRaw k l p w r s).K j)ᴴ * F * (gadgetRaw k l p w r s).K j = ((wt j : ℝ) : ℂ) • ((D (u j))ᴴ * F * D (u j)) := by
  have h0 := gadget_w0 w r hAB hr
  refine ⟨fun j => Complex.normSq r * Complex.normSq (![cpart true w, cpart true w, Complex.I * cpart false w,
      -(Complex.I * cpart false w)] j),
    fun j => ![Complex.I * cpart false w / cpart true w, -(Complex.I * cpart false w) / cpart true w,
      cpart true w / (Complex.I * cpart false w), cpart true w / -(Complex.I * cpart false w)] j, 0, fun _ => rfl,
    fun j => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), gadget_weights w r hr,
    gadget_turns_unit w hA hB hAB, ?_, ?_, gadget_t0_free w hA hfree, fun j F => gadget_shape k l p w r s hA hB F j⟩
  · show 0 < Complex.normSq r * Complex.normSq (![cpart true w, cpart true w, Complex.I * cpart false w,
      -(Complex.I * cpart false w)] 0); rw [h0]; norm_num
  · show Complex.normSq r * Complex.normSq (![cpart true w, cpart true w, Complex.I * cpart false w,
      -(Complex.I * cpart false w)] 0) < 1; rw [h0]; norm_num

/-- The x-reading, with a partner coin whose parts have norm one and the product of the first's conjugate with the
second real or imaginary, scaled to sum to one, has the reading's shape. -/
theorem xread_reading_shape {S : Type} (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ)
    (nxt : V3 → S) (hA : Complex.normSq (cpart true w) = 1) (hB : Complex.normSq (cpart false w) = 1)
    (hv : star (star (cpart true w) * cpart false w) = star (cpart true w) * cpart false w ∨
      star (star (cpart true w) * cpart false w) = -(star (cpart true w) * cpart false w))
    (hr : Complex.normSq r * 8 = 1) :
    ∃ (v : ℂ) (wR : Fin 8 → ℝ) (pos : Fin 8 → Bool) (x : Fin 8 → (Fin 2 → ℂ)),
      ‖v‖ = 1 ∧ (∀ j, 0 ≤ wR j) ∧ (∀ j, nsq (x j) = 1) ∧
      ∑ j, (if pos j then wR j else 0) = 1 ∧ ∑ j, (if pos j then 0 else wR j) = 1 ∧
      ∀ j F, PCf F → ((xreadRaw k1 l1 k2 l2 p w r nxt).K j)ᴴ * F * (xreadRaw k1 l1 k2 l2 p w r nxt).K j =
        ((wR j * (form F (x j)).re : ℝ) : ℂ) • Py (if pos j then v else -v) := by
  have hnA : ‖cpart true w‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq (cpart true w)
    rw [hA] at h
    nlinarith [norm_nonneg (cpart true w)]
  have hnB : ‖cpart false w‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq (cpart false w)
    rw [hB] at h
    nlinarith [norm_nonneg (cpart false w)]
  have hv1 : ‖star (cpart true w) * cpart false w‖ = 1 := by rw [norm_mul, norm_star, hnA, hnB, one_mul]
  have hBA : star (cpart false w) * cpart true w = star (star (cpart true w) * cpart false w) := by
    rw [star_mul, star_star]
  have hx : ∀ j : Fin 8, nsq (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] j) = 1 := by
    intro j; fin_cases j <;> simp [nsq]
  rcases hv with hv | hv
  · refine ⟨star (cpart true w) * cpart false w, fun _ => 2 * Complex.normSq r,
      ![false, true, true, false, true, false, false, true],
      ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1], ![0, 1]], hv1,
      fun _ => mul_nonneg zero_le_two (Complex.normSq_nonneg r), hx, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_eight]; simp; linarith
    · simp only [Fin.sum_univ_eight]; simp; linarith
    · intro j F hF
      rw [xread_shape k1 k2 l1 l2 p w r nxt hA hB F hF j]
      congr 2
      fin_cases j
      · exact mul_neg _ _
      · rfl
      · rfl
      · exact mul_neg _ _
      · exact hBA.trans hv
      · exact (mul_neg _ _).trans (congrArg Neg.neg (hBA.trans hv))
      · exact (mul_neg _ _).trans (congrArg Neg.neg (hBA.trans hv))
      · exact hBA.trans hv
  · refine ⟨star (cpart true w) * cpart false w, fun _ => 2 * Complex.normSq r,
      ![false, true, true, false, false, true, true, false],
      ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1], ![0, 1]], hv1,
      fun _ => mul_nonneg zero_le_two (Complex.normSq_nonneg r), hx, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_eight]; simp; linarith
    · simp only [Fin.sum_univ_eight]; simp; linarith
    · intro j F hF
      rw [xread_shape k1 k2 l1 l2 p w r nxt hA hB F hF j]
      congr 2
      fin_cases j
      · exact mul_neg _ _
      · rfl
      · rfl
      · exact mul_neg _ _
      · exact hBA.trans hv
      · exact (mul_neg _ _).trans ((congrArg Neg.neg (hBA.trans hv)).trans (neg_neg _))
      · exact (mul_neg _ _).trans ((congrArg Neg.neg (hBA.trans hv)).trans (neg_neg _))
      · exact hBA.trans hv


/-! ## 6. The one world's fragment at every situation -/

/-- At every situation, whichever way carries, take as available the world's clean gadget, its x-reading, and a third
instrument Q s summing to one with the quarter turn's shape and misses that turn by any unitary. Then there are
instruments at every situation whose operators and next situations are exactly these, and at every situation s0 the
fragment of steered trees of them has a sound representation of rank two whose effects come as near as one likes to
every positive contraction and whose states to every density matrix. -/
theorem the_one_worlds_gadget_and_x_reading_with_a_quarter_instrument_give_a_sound_representation_meeting_the_effect_and_state_parts
    (q : ℝ) (hq : 0 < q) (Q : Sit → RawInst Sit)
    (hQsum : ∀ s, ∑ j, ((Q s).K j)ᴴ * (Q s).K j = 1)
    (hQ : ∀ s, ∃ (m m' : ℕ) (e : Fin (Q s).n ≃ Fin m ⊕ Fin m') (Qm : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (Wm : Fin m' → M2),
      Qmᴴ * Qm = 1 ∧ Complex.normSq (Qm 0 0) = 1 / 2 ∧ Complex.normSq (Qm 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ q ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, (Wm i)ᴴ * Wm i = 1) ∧
      (∀ i F, ((Q s).K (e.symm (Sum.inl i)))ᴴ * F * (Q s).K (e.symm (Sum.inl i)) =
        ((wS i : ℝ) : ℂ) • ((D (α i) * Qm * D (β i))ᴴ * F * (D (α i) * Qm * D (β i)))) ∧
      (∀ i F, ((Q s).K (e.symm (Sum.inr i)))ᴴ * F * (Q s).K (e.symm (Sum.inr i)) =
        ((wM i : ℝ) : ℂ) • ((Wm i)ᴴ * F * Wm i))) :
    ∃ sem : (s : Sit) → Fin 3 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = Q s) ∧
      ∀ s0 : Sit, ∃ R : APFTarget.SoundRep (APFSib.Join.treeFragment (fun _ => Fin 3) sem s0), R.n = 2 ∧
        (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
          ∃ x, APFTarget.Near ε (R.e x) E) ∧
        (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
          ∃ s, APFTarget.Near ε (R.ρ s) ρ) := by
  refine ⟨fun s => ![
      ⟨(gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).n,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).K,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (gTotal_pos s))⟩,
      ⟨(xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).n,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).K,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).next,
        xread_complete _ _ _ _ _ _ _ _ (readCoin_fit s.2.1 s.2.2).1 (readCoin_fit s.2.1 s.2.2).2.1
          (normSq_scale 8 (by norm_num))⟩,
      ⟨(Q s).n, (Q s).K, (Q s).next, hQsum s⟩],
    fun s => (worldGadget_eq s).symm, fun s => (worldXread_eq s).symm, fun _ => rfl, fun s0 => ?_⟩
  refine APFSib.Join.the_fragment_of_trees_has_a_sound_representation_with_the_effect_and_state_parts_of_the_closure_reading
    q hq ?_ ?_ ?_ s0
  · intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB hfree
      (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro s
    obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
    obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
      (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
    exact ⟨1, v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
  · intro s
    obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, h⟩ := hQ s
    exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, h⟩

end APFSib.WorldJoin
