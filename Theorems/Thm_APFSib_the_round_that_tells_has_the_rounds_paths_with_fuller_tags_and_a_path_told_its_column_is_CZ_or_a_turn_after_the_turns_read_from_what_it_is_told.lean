/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_round_that_tells_has_the_rounds_paths_with_fuller_tags_and_a_path_told_its_column_is_CZ_or_a_turn_after_the_turns_read_from_what_it_is_told
title: The round that tells has the round's paths with fuller tags; and a path told its column is CZ, or a turn,
 after the turns read from what it is told
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:18 Pacific: "proceed", to this seat's line on the builder's row 239 and a round
 on the bringing that tells, with the turns it leaves as functions of what is told. This pass's Def. Row 220
 (through_one_helper, one_meeting_then_a_map_read_out, onWay4_diagonal, czOn); row 221 (pathMap); row 230
 (isTelling); rows 226, 234 and 240 (paths_bind, roundM, retag); flat_orth_cross.
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words.
 1. (thru2_rank_one, thru1_rank_one) Where the reading's branch map is a multiple of a column y beside a row ρ and
    the told map a column f beside a row e, what the helper has had done at given sides is a number times one
    fixed map W, the multiple of y beside e.
 2. (frob_smul, frob_self_ne, turnOf_zero, turnOf_smul) The ratio of two multiples of one map that is not nought
    is the ratio of the multipliers; against nought it is one.
 3. (onWay4_zero_map, diag_is_CZ_after_named_turns) A diagonal map d on the sides of u and v with d 0 0 not nought
    and d 0 0 d 1 1 = - d 1 0 d 0 1 is d 0 0 times the turn d x 0 / d 0 0 of u, the turn d 0 b / d 0 0 of v, and CZ.
 4. (a_path_with_both_meetings_told_its_column_is_CZ_after_the_turns_read_from_what_it_is_told) Where the
    reading's branch map is a multiple of a column beside a row with entries of one size, the held map has entries
    of one size and columns at right angles, and the told map is a column with entries of one size beside a row:
    tagTurnU and tagTurnV of what the end is told are of size one, and the path's map after the told map and any
    map on helper 3 is a multiple of those turns of u and v, CZ on u and v, and a map on helper 3.
 5. (a_path_with_one_meeting_told_its_column_is_a_turn_read_from_what_it_is_told) Where the reading does not tell,
    its branch map is a multiple of a column beside a row and the told map is a column with entries of one size
    beside a row: tagTurnU is of size one and the path's map is a multiple of that turn of u and a map on
    helper 3.
 6. (tell_bind, roundT_paths, roundT_forget, mem_roundTM) The round that tells has the paths the Def gives; with
    each tag cut down to the second program's they are row 234's round's paths; and what a path of it is.
note: In 4 and 5 the multiple may be nought; then the path weighs nothing. Nothing here names a world. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRoundThatTellsTheHelpersMapWithItsPathsAndTheTurnsOfTheTwoNumbersAsFunctionsOfWhatAnEndIsTold
import Theorems.Thm_APFSib_the_helper_brought_and_told_has_the_bringings_paths_with_fuller_tags_and_a_good_path_is_told_the_map_it_has_done_on_the_helper_since_before_the_reading
import Theorems.Thm_APFSib_every_programs_paths_keep_the_whole_of_every_vector_and_the_round_has_the_bringings_paths_each_followed_by_the_trys_with_the_shares_of_its_kinds_from_theirs
import Theorems.Thm_APFSib_the_weight_on_the_trys_paths_whose_reading_tells_falls_by_the_misses_share_at_each_depth_of_undo_and_a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn
import Theorems.Thm_APFSib_two_flat_numbers_met_then_a_quarter_word_success_on_the_second_make_a_flat_resource_and_every_quarter_word_success_is_flat_with_orthogonal_columns

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneTryThm APFSib.OneHelper APFSib.TryPaths APFSib.TryPathsThm APFSib.BridgeThm APFSib.Telling
  APFSib.Round APFSib.TellBring APFSib.TellBringThm APFSib.TellRound

namespace APFSib.TellRoundThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type}

/-! ## 1. What the helper has had done, as a multiple of one map -/

theorem thru2_rank_one (r1 r2 : Bool) (G : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (x b : Fin 2) :
    thru2 r1 r2 G (κ • Matrix.vecMulVec y ρ) (Matrix.vecMulVec f e) x b =
      (ρ (met r2 b) * G (met r2 b) (met r1 x) * f (met r1 x)) • (κ • Matrix.vecMulVec y e) := by
  unfold thru2
  generalize met r2 b = m2
  generalize met r1 x = m1
  ext a k
  fin_cases m1 <;> fin_cases m2 <;>
    simp [sideP, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply] <;> ring

theorem thru1_rank_one (r1 : Bool) (G : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (x : Fin 2) :
    thru1 r1 G (κ • Matrix.vecMulVec y ρ) (Matrix.vecMulVec f e) x =
      ((ρ ᵥ* G) (met r1 x) * f (met r1 x)) • (κ • Matrix.vecMulVec y e) := by
  unfold thru1
  generalize met r1 x = m1
  ext a k
  fin_cases m1 <;>
    simp [sideP, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.vecMul, dotProduct] <;> ring

/-! ## 2. The ratio of two multiples of one map -/

theorem frob_smul (a b : ℂ) (W : M2') : frob (a • W) (b • W) = a * star b * frob W W := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem frob_self_ne (W : M2') (hW : W ≠ 0) : frob W W ≠ 0 := by
  intro h
  apply hW
  have e : frob W W = ((∑ a, ∑ k, Complex.normSq (W a k) : ℝ) : ℂ) := by
    simp only [frob, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]
  rw [e, Complex.ofReal_eq_zero] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (W a k)))).mp h
  ext a k
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (W a k))).mp
    (h1 a (Finset.mem_univ a)) k (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp h2

theorem turnOf_zero (M : M2') : turnOf M 0 = 1 := by
  simp [turnOf, frob]

theorem turnOf_smul (a b : ℂ) (W : M2') (hW : W ≠ 0) (hb : b ≠ 0) : turnOf (a • W) (b • W) = a / b := by
  have hF := frob_self_ne W hW
  have hsb : star b ≠ 0 := star_ne_zero.mpr hb
  unfold turnOf
  rw [frob_smul, frob_smul, if_neg (mul_ne_zero (mul_ne_zero hb hsb) hF)]
  field_simp

/-! ## 3. A diagonal map that is CZ after named turns -/

theorem onWay4_zero_map (i : Fin 4) : onWay4 i (0 : M2') = 0 := by
  have h := APFSib.OneHelperThm.onWay4_smul i 0 (0 : M2')
  simpa using h

theorem diag_is_CZ_after_named_turns (u v : Fin 4) (d : Fin 2 → Fin 2 → ℂ) (h00 : d 0 0 ≠ 0)
    (hcz : d 0 0 * d 1 1 = -(d 1 0 * d 0 1)) :
    (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) =
      d 0 0 • (onWay4 u (Matrix.diagonal fun x => d x 0 / d 0 0) *
        onWay4 v (Matrix.diagonal fun b => d 0 b / d 0 0) * czOn u v) := by
  have key : ∀ x b : Fin 2, d x b =
      d 0 0 * (d x 0 / d 0 0 * (d 0 b / d 0 0) * (if x = 1 ∧ b = 1 then -1 else 1)) := by
    intro x b
    fin_cases x <;> fin_cases b
    · simp [h00]
    · simp [h00]
      field_simp
    · simp [h00]
      field_simp
    · simp
      field_simp
      linear_combination hcz
  simp only [APFSib.OneHelperThm.onWay4_diagonal, czOn, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext w
  simp only [Pi.smul_apply, smul_eq_mul]
  exact key _ _

/-! ## 4. A path with both meetings, told its column -/

/-- **A path with both meetings, told its column, is CZ after the turns read from what it is told.** -/
theorem a_path_with_both_meetings_told_its_column_is_CZ_after_the_turns_read_from_what_it_is_told (u v : Fin 4)
    (hu : u ≠ 3) (hv : v ≠ 3) (r1 r2 : Bool) (G R X : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (kw : M2')
    (hR : R = κ • Matrix.vecMulVec y ρ) (hX : X = Matrix.vecMulVec f e)
    (hf : ‖f 1‖ = ‖f 0‖) (hf0 : f 0 ≠ 0) (hρ : ‖ρ 1‖ = ‖ρ 0‖) (hρ0 : ρ 0 ≠ 0)
    (hm : ∀ i j, ‖G i j‖ = ‖G 0 0‖) (h0 : G 0 0 ≠ 0)
    (ho : star (G 0 0) * G 0 1 + star (G 1 0) * G 1 1 = 0) :
    (∀ a, ‖tagTurnU (some X, TryTag.gate r1 r2 G R) a‖ = 1) ∧
    (∀ a, ‖tagTurnV (some X, TryTag.gate r1 r2 G R) a‖ = 1) ∧
    ∃ (c : ℂ) (X' : M2'), pathMap u v (TryTag.gate r1 r2 G R) * onWay4 3 (X * kw) =
      c • (onWay4 u (Matrix.diagonal (tagTurnU (some X, TryTag.gate r1 r2 G R))) *
        onWay4 v (Matrix.diagonal (tagTurnV (some X, TryTag.gate r1 r2 G R))) * czOn u v * onWay4 3 X') := by
  subst hR
  subst hX
  have hx := APFSib.MakeResThm.flat_orth_cross G hm h0 ho
  have nf : ∀ a, ‖f a‖ = ‖f 0‖ := fun a => by
    fin_cases a
    · rfl
    · exact hf
  have nρ : ∀ a, ‖ρ a‖ = ‖ρ 0‖ := fun a => by
    fin_cases a
    · rfl
    · exact hρ
  obtain ⟨d, hd⟩ : ∃ d : Fin 2 → Fin 2 → ℂ,
      d = fun x b => ρ (met r2 b) * G (met r2 b) (met r1 x) * f (met r1 x) := ⟨_, rfl⟩
  have nd : ∀ x b, ‖d x b‖ = ‖ρ 0‖ * ‖G 0 0‖ * ‖f 0‖ := fun x b => by
    rw [hd, norm_mul, norm_mul, nρ, hm, nf]
  have hn : ‖ρ 0‖ * ‖G 0 0‖ * ‖f 0‖ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hρ0) (norm_ne_zero_iff.mpr h0)) (norm_ne_zero_iff.mpr hf0)
  have hd00 : d 0 0 ≠ 0 := fun h => hn (by rw [← nd 0 0, h, norm_zero])
  have hcz : d 0 0 * d 1 1 = -(d 1 0 * d 0 1) := by
    rw [hd]
    cases r1 <;> cases r2 <;> simp [met] <;> linear_combination (ρ 0 * ρ 1 * f 0 * f 1) * hx
  have hthru : ∀ x b, thru2 r1 r2 G (κ • Matrix.vecMulVec y ρ) (Matrix.vecMulVec f e) x b =
      d x b • (κ • Matrix.vecMulVec y e) := fun x b => by
    rw [thru2_rank_one, hd]
  have hpath : pathMap u v (TryTag.gate r1 r2 G (κ • Matrix.vecMulVec y ρ)) *
      onWay4 3 (Matrix.vecMulVec f e * kw) =
      (Matrix.diagonal fun w : W4 => d (side4 u w) (side4 v w)) *
        onWay4 3 ((κ • Matrix.vecMulVec y e) * kw) := by
    have h1 := APFSib.OneHelperThm.through_one_helper u v hu hv r1 r2 y ρ f (e ᵥ* kw) G
    rw [Matrix.vecMulVec_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, hd]
    simp only [pathMap, APFSib.OneHelperThm.onWay4_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [h1]
  by_cases hW : κ • Matrix.vecMulVec y e = 0
  · have tU : ∀ a, tagTurnU (some (Matrix.vecMulVec f e), TryTag.gate r1 r2 G (κ • Matrix.vecMulVec y ρ)) a = 1 :=
      fun a => by
        show turnOf (thru2 r1 r2 G _ _ a 0) (thru2 r1 r2 G _ _ 0 0) = 1
        rw [hthru 0 0, hW, smul_zero]
        exact turnOf_zero _
    have tV : ∀ a, tagTurnV (some (Matrix.vecMulVec f e), TryTag.gate r1 r2 G (κ • Matrix.vecMulVec y ρ)) a = 1 :=
      fun a => by
        show turnOf (thru2 r1 r2 G _ _ 0 a) (thru2 r1 r2 G _ _ 0 0) = 1
        rw [hthru 0 0, hW, smul_zero]
        exact turnOf_zero _
    refine ⟨fun a => by rw [tU a, norm_one], fun a => by rw [tV a, norm_one], 0, 0, ?_⟩
    rw [hpath, hW, Matrix.zero_mul, onWay4_zero_map, Matrix.mul_zero, zero_smul]
  · have tU : ∀ a, tagTurnU (some (Matrix.vecMulVec f e), TryTag.gate r1 r2 G (κ • Matrix.vecMulVec y ρ)) a =
        d a 0 / d 0 0 := fun a => by
      show turnOf (thru2 r1 r2 G _ _ a 0) (thru2 r1 r2 G _ _ 0 0) = _
      rw [hthru a 0, hthru 0 0]
      exact turnOf_smul _ _ _ hW hd00
    have tV : ∀ a, tagTurnV (some (Matrix.vecMulVec f e), TryTag.gate r1 r2 G (κ • Matrix.vecMulVec y ρ)) a =
        d 0 a / d 0 0 := fun a => by
      show turnOf (thru2 r1 r2 G _ _ 0 a) (thru2 r1 r2 G _ _ 0 0) = _
      rw [hthru 0 a, hthru 0 0]
      exact turnOf_smul _ _ _ hW hd00
    refine ⟨fun a => by rw [tU a, norm_div, nd, nd, div_self hn],
      fun a => by rw [tV a, norm_div, nd, nd, div_self hn],
      d 0 0, (κ • Matrix.vecMulVec y e) * kw, ?_⟩
    rw [funext tU, funext tV, hpath, diag_is_CZ_after_named_turns u v d hd00 hcz, Matrix.smul_mul]

/-! ## 5. A path with one meeting, told its column -/

/-- **A path with one meeting whose reading does not tell, told its column, is a turn read from what it is told.** -/
theorem a_path_with_one_meeting_told_its_column_is_a_turn_read_from_what_it_is_told (u v : Fin 4) (hu : u ≠ 3)
    (r1 : Bool) (G R X : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (kw : M2')
    (hR : R = κ • Matrix.vecMulVec y ρ) (hX : X = Matrix.vecMulVec f e) (hf : ‖f 1‖ = ‖f 0‖)
    (ht : isTelling (TryTag.undo r1 G R) = false) :
    (∀ a, ‖tagTurnU (some X, TryTag.undo r1 G R) a‖ = 1) ∧
    ∃ (c : ℂ) (X' : M2'), pathMap u v (TryTag.undo r1 G R) * onWay4 3 (X * kw) =
      c • (onWay4 u (Matrix.diagonal (tagTurnU (some X, TryTag.undo r1 G R))) * onWay4 3 X') := by
  have hq : ∀ a : Fin 2, ‖(R * G) a 1‖ = ‖(R * G) a 0‖ := by
    by_contra h
    have h' : isTelling (TryTag.undo r1 G R) = true := by
      simp only [isTelling]
      exact decide_eq_true h
    rw [ht] at h'
    exact Bool.false_ne_true h'
  subst hR
  subst hX
  have nf : ∀ a, ‖f a‖ = ‖f 0‖ := fun a => by
    fin_cases a
    · rfl
    · exact hf
  obtain ⟨d, hd⟩ : ∃ d : Fin 2 → ℂ, d = fun x => (ρ ᵥ* G) (met r1 x) * f (met r1 x) := ⟨_, rfl⟩
  have hthru : ∀ x, thru1 r1 G (κ • Matrix.vecMulVec y ρ) (Matrix.vecMulVec f e) x =
      d x • (κ • Matrix.vecMulVec y e) := fun x => by
    rw [thru1_rank_one, hd]
  have hpath : pathMap u v (TryTag.undo r1 G (κ • Matrix.vecMulVec y ρ)) *
      onWay4 3 (Matrix.vecMulVec f e * kw) =
      onWay4 u (Matrix.diagonal d) * onWay4 3 ((κ • Matrix.vecMulVec y e) * kw) := by
    have h1 := APFSib.OneHelperThm.one_meeting_then_a_map_read_out u hu r1 y ρ f (e ᵥ* kw) G
    rw [Matrix.vecMulVec_mul, Matrix.smul_mul, Matrix.vecMulVec_mul, APFSib.OneHelperThm.onWay4_diagonal, hd]
    simp only [pathMap, APFSib.OneHelperThm.onWay4_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [h1]
  by_cases hW : κ • Matrix.vecMulVec y e = 0
  · have tU : ∀ a, tagTurnU (some (Matrix.vecMulVec f e), TryTag.undo r1 G (κ • Matrix.vecMulVec y ρ)) a = 1 :=
      fun a => by
        show turnOf (thru1 r1 G _ _ a) (thru1 r1 G _ _ 0) = 1
        rw [hthru 0, hW, smul_zero]
        exact turnOf_zero _
    refine ⟨fun a => by rw [tU a, norm_one], 0, 0, ?_⟩
    rw [hpath, hW, Matrix.zero_mul, onWay4_zero_map, Matrix.mul_zero, zero_smul]
  · -- the reading's row after the held map has entries of one size
    have hky : ∃ a : Fin 2, κ * y a ≠ 0 := by
      by_contra hall
      apply hW
      ext a k
      have ha : κ * y a = 0 := by
        by_contra hne
        exact hall ⟨a, hne⟩
      rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ← mul_assoc, ha, zero_mul]
      rfl
    obtain ⟨a, ha⟩ := hky
    have hRG : ∀ k : Fin 2, (κ • Matrix.vecMulVec y ρ * G) a k = κ * y a * (ρ ᵥ* G) k := fun k => by
      rw [Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        mul_assoc]
    have nq : ‖(ρ ᵥ* G) 1‖ = ‖(ρ ᵥ* G) 0‖ := by
      have h := hq a
      rw [hRG 1, hRG 0, norm_mul (κ * y a), norm_mul (κ * y a)] at h
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) h
    have nqa : ∀ m : Fin 2, ‖(ρ ᵥ* G) m‖ = ‖(ρ ᵥ* G) 0‖ := fun m => by
      fin_cases m
      · rfl
      · exact nq
    have nd : ∀ x, ‖d x‖ = ‖(ρ ᵥ* G) 0‖ * ‖f 0‖ := fun x => by
      rw [hd, norm_mul, nqa, nf]
    by_cases hd0 : d 0 = 0
    · have tU : ∀ a, tagTurnU (some (Matrix.vecMulVec f e), TryTag.undo r1 G (κ • Matrix.vecMulVec y ρ)) a = 1 :=
        fun a => by
          show turnOf (thru1 r1 G _ _ a) (thru1 r1 G _ _ 0) = 1
          rw [hthru 0, hd0, zero_smul]
          exact turnOf_zero _
      have hz : ‖(ρ ᵥ* G) 0‖ * ‖f 0‖ = 0 := by rw [← nd 0, hd0, norm_zero]
      have hdz : d = fun _ => 0 := funext fun x => norm_eq_zero.mp ((nd x).trans hz)
      refine ⟨fun a => by rw [tU a, norm_one], 0, 0, ?_⟩
      rw [hpath, hdz, Matrix.diagonal_zero, onWay4_zero_map, Matrix.zero_mul, zero_smul]
    · have tU : ∀ a, tagTurnU (some (Matrix.vecMulVec f e), TryTag.undo r1 G (κ • Matrix.vecMulVec y ρ)) a =
          d a / d 0 := fun a => by
        show turnOf (thru1 r1 G _ _ a) (thru1 r1 G _ _ 0) = _
        rw [hthru a, hthru 0]
        exact turnOf_smul _ _ _ hW hd0
      have hn : ‖(ρ ᵥ* G) 0‖ * ‖f 0‖ ≠ 0 := fun h => hd0 (norm_eq_zero.mp ((nd 0).trans h))
      have hdd : Matrix.diagonal d = d 0 • Matrix.diagonal (fun x => d x / d 0) := by
        rw [← Matrix.diagonal_smul]
        congr 1
        funext x
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      refine ⟨fun a => by rw [tU a, norm_div, nd, nd, div_self hn], d 0, (κ • Matrix.vecMulVec y e) * kw, ?_⟩
      rw [funext tU, hpath, hdd, APFSib.OneHelperThm.onWay4_smul, Matrix.smul_mul]

/-! ## 6. The round that tells -/

/-- Paths each followed by one end told a new tag are the paths with their tags changed. -/
theorem tell_bind {T T' : Type} (g : T → T') (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    (m.bind fun y => ({(g y.1, y.2.1, 1)} : Multiset (T' × (Fin 4 → S) × Matrix W4 W4 ℂ)).map (after y.2.2)) =
      m.map (retag g) := by
  simp only [Multiset.map_singleton, after, Matrix.one_mul]
  rw [Multiset.bind_singleton]
  rfl

theorem roundT_paths {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {α T : Type}
    (B : HProg sem meets (Option α)) (Tr : HProg sem meets T) (t0 : T) (s : Fin 4 → S)
    (mB : Multiset (Option α × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hB : HasPaths B s mB)
    (mT : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hT : ∀ e, HasPaths Tr e (mT e)) :
    HasPaths (roundT B Tr t0) s (roundTM mB mT t0) := by
  refine paths_bind B _ s mB hB
    (fun o e => o.elim ({((none, t0), e, 1)} : Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ))
      (fun a => (mT e).bind fun y =>
        ({((some a, y.1), y.2.1, 1)} : Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
          (after y.2.2)))
    (fun o e => ?_)
  cases o with
  | none => exact paths_ret (none, t0) e
  | some a =>
    exact paths_bind Tr _ e (mT e) (hT e) (fun t e' => {((some a, t), e', 1)})
      (fun t e' => paths_ret (some a, t) e')

/-- **The round that tells has the round's paths with fuller tags.** -/
theorem roundT_forget {α : Type} (mB : Multiset (Option α × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    (roundTM mB mT TryTag.none).map (retag Prod.snd) = roundM (mB.map (retag Option.isSome)) mT := by
  unfold roundTM roundM
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr (fun x _ => ?_)
  rw [map_retag_after]
  obtain ⟨o, e, K⟩ := x
  cases o with
  | none => rfl
  | some a =>
    show Multiset.map (after K) (Multiset.map (retag Prod.snd) ((mT e).bind fun y =>
      ({((some a, y.1), y.2.1, 1)} : Multiset ((Option α × TryTag) × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
        (after y.2.2))) = Multiset.map (after K) (mT e)
    rw [tell_bind, Multiset.map_map, Multiset.map_map]
    rfl

/-- What a path of the round that tells is. -/
theorem mem_roundTM {α T : Type} (mB : Multiset (Option α × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (mT : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (t0 : T)
    (x : (Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ) (hx : x ∈ roundTM mB mT t0) :
    ∃ w ∈ mB, (∃ a, w.1 = some a ∧ ∃ y ∈ mT w.2.1, x = ((some a, y.1), y.2.1, y.2.2 * w.2.2)) ∨
      (w.1 = none ∧ x = ((none, t0), w.2.1, w.2.2)) := by
  unfold roundTM at hx
  obtain ⟨w, hw, hxw⟩ := Multiset.mem_bind.mp hx
  refine ⟨w, hw, ?_⟩
  obtain ⟨o, e, K⟩ := w
  cases o with
  | none =>
    right
    have h' : x ∈ ({((none, t0), e, 1)} :
        Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ)).map (after K) := hxw
    rw [Multiset.map_singleton, Multiset.mem_singleton] at h'
    refine ⟨rfl, ?_⟩
    rw [h']
    show ((none, t0), e, (1 : Matrix W4 W4 ℂ) * K) = ((none, t0), e, K)
    rw [Matrix.one_mul]
  | some a =>
    left
    have h' : x ∈ ((mT e).bind fun y =>
        ({((some a, y.1), y.2.1, 1)} : Multiset ((Option α × T) × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
          (after y.2.2)).map (after K) := hxw
    rw [tell_bind, Multiset.map_map] at h'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h'
    exact ⟨a, rfl, y, hy, rfl⟩

end APFSib.TellRoundThm
