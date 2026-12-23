/-
name: APFSib_a_number_for_each_answer_of_a_trial_with_every_record_kept_that_meets_six_conditions_is_the_answers_share_and_the_shares_meet_them
title: A number for each answer of a trial with every record kept that meets six conditions is the answer's share, and the shares meet them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. evened_out: beside a further member, a second asking leaves every answer with nothing, or with one and the same vector; each first answer has as many of the second kind as its share.
 2. names_change_unseen, pays_nothing: two such answers may change names and all later shares agree.
 3. the_chance_of_a_record_is_its_share: numbers that meet the conditions of `ChancesOfRecords` are the shares. the_shares_are_chances_of_records: the shares meet them.
note: The conditions are hypotheses. Their readings are not ruled, and no probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_OneAskingAfterAnotherAMemberHeldBesideAndWhatIsAskedOfChancesOfRecords
import Theorems.Thm_APFSib_with_every_record_an_answer_what_each_answer_leaves_is_one_vector_whose_size_is_its_share_and_trials_that_leave_the_same_vectors_agree_in_every_later_question
import Theorems.Thm_APFSib_with_a_further_condition_on_a_member_held_beside_the_chances_are_the_shares_by_counting_rings_with_each_question_that_is_summed_of_one_branch
import Theorems.Thm_APFSib_rings_that_all_read_alike_are_counted_by_one_branch_that_keeps_some_of_them_and_doing_nothing_returns_the_whole
import Theorems.Thm_APFSib_a_turn_with_rational_entries_carries_one_vector_to_another_of_its_length_and_leaves_a_vector_they_meet_alike_and_each_such_turn_is_one_change_with_one_branch
import Definitions.Def_APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
import Definitions.Def_APFSib_WhatIsAskedOfChancesWhenAnotherMemberIsHeldBeside
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n k j : ℕ}

section two_members

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **29. The asking evened out.** Take any preparation and any asking with every record kept. Hold a second member beside it, and
when an answer has come, ask a second question. Every answer of the two together then pays nothing, or leaves one and the same thing. And
each first answer has, under it, as many that pay as its share. -/
theorem evened_out (P : Prep n) (M : Full eps (T n) k) : ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ j : ℕ, ∃ R : Later eps (T (n * m)) k j, ∃ live : Fin k → Finset (Fin j), ∃ c : ℕ,
    ∃ u : Fin (n * m) → ℂ, 1 ≤ c ∧ (∀ o, M.of eps (T n) P o = ((live o).card : ℝ) / c) ∧
      ∀ o x, does R.L (R.S o x) *ᵥ (does (M.alongside eps heps T hT m).L ((M.alongside eps heps T hT m).S o) *ᵥ famNum (besideIt P (ones m hm)).1) = if x ∈ live o then u else 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 P.2
  -- the sizes are whole numbers
  choose g hg using a_familys_number_is_whole P.1
  have whole : ∀ (l : ℕ) (f : Fin l → GaussianInt), star (fun i => (f i).toComplex) ⬝ᵥ (fun i => (f i).toComplex) = ((∑ i, (f i).norm.toNat : ℕ) : ℂ) := fun l f => by
    rw [dotProduct]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, ← GaussianInt.intCast_real_norm]
    have := Int.toNat_of_nonneg (GaussianInt.norm_nonneg (f i))
    push_cast; rw [← Int.cast_natCast (R := ℂ), this]
  have fam : famNum P.1 = fun i => (g i).toComplex := funext hg
  choose f hf using fun o => a_familys_number_is_whole (endsAfter (M.S o) P.1)
  have ends : ∀ o, runNum (M.S o) *ᵥ famNum P.1 = fun i => (f o i).toComplex := fun o => by rw [← endsAfter_num]; exact funext (hf o)
  let s : ℕ := ∑ i, (g i).norm.toNat
  let h : Fin k → ℕ := fun o => ∑ i, (f o i).norm.toNat
  have hs : star (famNum P.1) ⬝ᵥ famNum P.1 = (s : ℂ) := by rw [fam]; exact whole _ _
  have s1 : 1 ≤ s := by
    have : (s : ℂ) ≠ 0 := by rw [← hs]; exact fun z => P.2 (dotProduct_star_self_eq_zero.1 z)
    exact Nat.one_le_iff_ne_zero.2 fun z => this (by rw [z, Nat.cast_zero])
  have hh : ∀ o, star (runNum (M.S o) *ᵥ famNum P.1) ⬝ᵥ (runNum (M.S o) *ᵥ famNum P.1) = (h o : ℂ) := fun o => by rw [ends]; exact whole _ _
  have L0 : (M.L : ℂ) ≠ 0 := by have := M.hL; exact_mod_cast (show M.L ≠ 0 by omega)
  let C : ℕ := 1 + ∑ o, h o
  have hC : ∀ o, h o ≤ C := fun o => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  have C1 : 1 ≤ C := Nat.le_add_right _ _
  let m : ℕ := (C * M.L) ^ 2
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (Nat.mul_pos C1 M.hL)
  have room : ∀ o, h o ≤ n * m := fun o => by
    have n1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.2
    have a : C ≤ C * M.L := Nat.le_mul_of_pos_right _ M.hL
    have b : C * M.L ≤ m := Nat.le_self_pow (by norm_num) _
    exact (hC o).trans (a.trans (b.trans (Nat.le_mul_of_pos_left _ n1)))
  let w : Fin k → Fin (n * m) → ℂ := fun o => both (does M.L (M.S o)) 1 *ᵥ famNum (besideIt P (ones m hm)).1
  have w_at : ∀ o i a, w o (ringAt (i, a)) = (does M.L (M.S o) *ᵥ famNum P.1) i := fun o i a => by
    show (both _ 1 *ᵥ famNum (besideIt P (ones m hm)).1) _ = _
    rw [beside_num, ones_num, mul_one]
  let τ : Fin k → Fin (n * m) → ℂ := fun o x => if (x : ℕ) < h o then (C : ℂ) else 0
  have size : ∀ o, star (does M.L (M.S o) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = ((M.L : ℂ)⁻¹) ^ 2 * h o := fun o => by
    rw [does, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, hh, star_inv₀, Complex.star_def, Complex.conj_natCast, smul_eq_mul, smul_eq_mul]; ring
  have long : ∀ o, star (w o) ⬝ᵥ w o = star (τ o) ⬝ᵥ τ o := fun o => by
    have a : star (w o) ⬝ᵥ w o = (m : ℂ) * (((M.L : ℂ)⁻¹) ^ 2 * h o) := by
      rw [← size, dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
      simp only [Pi.star_apply, w_at, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]; rfl
    have b : star (τ o) ⬝ᵥ τ o = (h o : ℂ) * (C : ℂ) ^ 2 := by
      have : ∀ x, star (τ o) x * τ o x = if (x : ℕ) < h o then (C : ℂ) ^ 2 else 0 := fun x => by
        rw [Pi.star_apply]; simp only [τ]; split_ifs
        · rw [Complex.star_def, Complex.conj_natCast]; ring
        · simp
      rw [dotProduct]; simp only [this]
      rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right (room o), nsmul_eq_mul]
    rw [a, b]; simp only [m]; push_cast; field_simp
  have nat_rat : ∀ N : ℕ, (N : ℂ) ∈ ratParts := fun N => natCast_mem ratParts N
  have rw' : ∀ o x, w o x ∈ ratParts := fun o x => by
    obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective x
    rw [w_at, does, smul_mulVec, Pi.smul_apply, ends, smul_eq_mul]
    refine ratParts.mul_mem ?_ ⟨((f o i).re : ℚ), ((f o i).im : ℚ), by simp, by simp⟩
    exact ⟨(M.L : ℚ)⁻¹, 0, by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; push_cast; rfl, by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]; simp⟩
  have rτ : ∀ o x, τ o x ∈ ratParts := fun o x => by simp only [τ]; split_ifs; exacts [nat_rat _, ratParts.zero_mem]
  choose Un hU ha _ hr using fun o => carried_across (w o) (τ o) 0 (long o) (by simp) (rw' o) (rτ o)
  -- turn, read which ring, and put it to the first
  let z₀ : Fin (n * m) := ⟨0, Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.2) hm⟩
  let K : Fin k × Fin (n * m) → Matrix (Fin (n * m)) (Fin (n * m)) ℂ := fun p => vecMulVec (Pi.single z₀ 1) (Un p.1 p.2)
  obtain ⟨L, hL, S, hS⟩ := branches_that_do K fun p a b => by
    show vecMulVec (Pi.single z₀ 1) (Un p.1 p.2) a b ∈ ratParts
    rw [vecMulVec_apply]
    refine ratParts.mul_mem ?_ (hr _ _ _)
    by_cases e : a = z₀
    · subst e; rw [Pi.single_eq_same]; exact ratParts.one_mem
    · rw [Pi.single_eq_of_ne e]; exact ratParts.zero_mem
  have keep : ∀ o, ∑ x, (does L (S (o, x)))ᴴ * does L (S (o, x)) = 1 := fun o => by
    rw [← hU o]; ext a b
    rw [Matrix.sum_apply, mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hS]; simp only [K]
    rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_apply, Pi.smul_apply, conjTranspose_apply]
    have : star (Pi.single z₀ (1 : ℂ)) ⬝ᵥ Pi.single z₀ (1 : ℂ) = 1 := by simp
    rw [this, one_smul, Pi.star_apply]
  refine ⟨m, hm, n * m, ⟨L, fun o x => S (o, x), hL, fun o => (all_iff eps heps (T _) (hT _) L hL _).2 (keep o)⟩, fun o => Finset.univ.filter fun x => (x : ℕ) < h o, M.L ^ 2 * s,
    (C : ℂ) • Pi.single z₀ 1, Nat.mul_pos (Nat.pow_pos M.hL) s1, fun o => ?_, fun o x => ?_⟩
  · rw [of_vec eps heps (T n) (hT n), size, hs, Fin.card_filter_val_lt, min_eq_right (room o)]
    have : ((M.L : ℂ)⁻¹) ^ 2 * (h o : ℂ) = ((((M.L : ℝ)⁻¹) ^ 2 * h o : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re, Complex.natCast_re]
    have a : (M.L : ℝ) ≠ 0 := by have := M.hL; exact_mod_cast (show M.L ≠ 0 by omega)
    have b : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    push_cast; field_simp
  · show does L (S (o, x)) *ᵥ (does (M.L * 1) (branchOfBoth (M.S o) [[]]) *ᵥ _) = _
    rw [does_alongside eps T, show both (does M.L (M.S o)) 1 *ᵥ famNum (besideIt P (ones m hm)).1 = w o from rfl, hS]
    simp only [K]
    rw [vecMulVec_mulVec, op_smul_eq_smul, show Un o x ⬝ᵥ w o = (Un o *ᵥ w o) x from rfl, ha]
    simp only [τ, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp

/-- An evened-out trial: whatever two paying answers change names, nothing later tells. So too for two that pay nothing. -/
theorem names_change_unseen {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (R : Later eps (T g) k j) (live : Fin k → Finset (Fin j)) (u : Fin g → ℂ)
    (h : ∀ o x, does R.L (R.S o x) *ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = if x ∈ live o then u else 0) (z z' : Fin (k * j))
    (hz : (finProdFinEquiv.symm z).2 ∈ live (finProdFinEquiv.symm z).1) (hz' : (finProdFinEquiv.symm z').2 ∈ live (finProdFinEquiv.symm z').1) :
    NothingLaterTells eps (T g) ((M.andThen eps heps (T g) (hT g) R).named eps (T g) (Equiv.swap z z')) (M.andThen eps heps (T g) (hT g) R) P P := by
  have at_ : ∀ y, does (M.andThen eps heps (T g) (hT g) R).L ((M.andThen eps heps (T g) (hT g) R).S y) *ᵥ famNum P.1 =
      if (finProdFinEquiv.symm y).2 ∈ live (finProdFinEquiv.symm y).1 then u else 0 := fun y => by
    show does (R.L * M.L) (through (R.S _ _) (M.S _) [[]]) *ᵥ famNum P.1 = _
    rw [does_through, ← mulVec_mulVec, h]
  refine nothing_later_tells eps heps (T g) (hT g) _ _ P fun y => ?_
  show does (M.andThen eps heps (T g) (hT g) R).L ((M.andThen eps heps (T g) (hT g) R).S (Equiv.swap z z' y)) *ᵥ famNum P.1 = _
  rw [at_, at_]
  by_cases a : y = z
  · subst a; rw [Equiv.swap_apply_left, if_pos hz, if_pos hz']
  · by_cases b : y = z'
    · subst b; rw [Equiv.swap_apply_right, if_pos hz, if_pos hz']
    · rw [Equiv.swap_apply_of_ne_of_ne a b]

/-- And an answer that is left with nothing has no share. -/
theorem pays_nothing {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (R : Later eps (T g) k j) (o : Fin k) (x : Fin j)
    (h : does R.L (R.S o x) *ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = 0) : (M.andThen eps heps (T g) (hT g) R).of eps (T g) P (finProdFinEquiv (o, x)) = 0 := by
  rw [of_vec eps heps (T g) (hT g)]
  have : does (M.andThen eps heps (T g) (hT g) R).L ((M.andThen eps heps (T g) (hT g) R).S (finProdFinEquiv (o, x))) *ᵥ famNum P.1 = 0 := by
    show does (R.L * M.L) (through (R.S (finProdFinEquiv.symm (finProdFinEquiv (o, x))).1 (finProdFinEquiv.symm (finProdFinEquiv (o, x))).2)
      (M.S (finProdFinEquiv.symm (finProdFinEquiv (o, x))).1) [[]]) *ᵥ famNum P.1 = 0
    rw [Equiv.symm_apply_apply, does_through, ← mulVec_mulVec, h]
  rw [this]; simp

/-- **30. The chance is the share:** one preparation, one apparatus, and every record an answer. -/
theorem the_chance_of_a_record_is_its_share (chance : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) (h : ChancesOfRecords eps heps T hT chance)
    (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : chance k g P M o = M.of eps (T g) P o := by
  classical
  obtain ⟨m, hm, j, R, live, c, u, c1, sh, even⟩ := evened_out eps heps T hT P M
  let M' := M.alongside eps heps T hT m
  let P' := besideIt P (ones m hm)
  let N := M'.andThen eps heps (T (g * m)) (hT _) R
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have dead : ∀ o x, x ∉ live o → chance (k * j) (g * m) P' N (finProdFinEquiv (o, x)) = 0 := fun o x hx =>
    h.nought _ _ _ _ _ (pays_nothing eps heps T hT P' M' R o x (by rw [even, if_neg hx]))
  have same : ∀ o x o' x', x ∈ live o → x' ∈ live o' → chance (k * j) (g * m) P' N (finProdFinEquiv (o, x)) = chance (k * j) (g * m) P' N (finProdFinEquiv (o', x')) := fun o x o' x' hx hx' => by
    have a := h.whole _ _ _ _ _ _ (names_change_unseen eps heps T hT P' M' R live u even (finProdFinEquiv (o, x)) (finProdFinEquiv (o', x'))
      (by rw [Equiv.symm_apply_apply]; exact hx) (by rw [Equiv.symm_apply_apply]; exact hx'))
    exact (congrFun a _).symm.trans ((h.names _ _ _ _ _ _).trans (by rw [Equiv.swap_apply_left]))
  have back : ∀ o, chance k g P M o = ∑ x, chance (k * j) (g * m) P' N (finProdFinEquiv (o, x)) := fun o => by
    rw [← h.beside k g m P (ones m hm) M]; exact h.stays _ _ _ _ _ _ _
  have total : ∑ o, (live o).card = c := by
    have : ∑ o, M.of eps (T g) P o = 1 := M.all (alone P)
    rw [Finset.sum_congr rfl fun o _ => sh o, ← Finset.sum_div, div_eq_one_iff_eq c0] at this
    exact_mod_cast this
  obtain ⟨o₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ o, (live o).card ≠ 0 by omega)
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h₁)
  have each : ∀ o, chance k g P M o = (live o).card * chance (k * j) (g * m) P' N (finProdFinEquiv (o₁, x₁)) := fun o => by
    rw [back, ← Finset.sum_subset (Finset.subset_univ (live o)) fun x _ hx => dead o x hx, Finset.sum_congr rfl fun x hx => same o x o₁ x₁ hx hx₁,
      Finset.sum_const, nsmul_eq_mul]
  have whole := h.one k g P M
  simp only [each] at whole
  rw [← Finset.sum_mul, ← Nat.cast_sum, total] at whole
  have γ : chance (k * j) (g * m) P' N (finProdFinEquiv (o₁, x₁)) = 1 / c := by rw [eq_div_iff c0]; linarith
  rw [each, sh, γ, mul_one_div]

/-- **31. And the shares are such chances.** -/
theorem the_shares_are_chances_of_records : ChancesOfRecords eps heps T hT fun _ g P M => M.of eps (T g) P where
  whole k g P P' M M' h := funext fun o => by
    have red : ∀ (M : Full eps (T g) k) (P : Prep g), share eps (T g) (1 * 1) (1 * M.L) (after [[[]]] [M.S o]) (alone P).1 = M.of eps (T g) P o := fun M P => by
      rw [(the_share_is_a_trace eps heps (T g) (hT g) _ _ (Nat.mul_pos one_pos one_pos) (Nat.mul_pos one_pos M.hL) _ (alone P)).2, one_event_after_another, LinearMap.comp_apply,
        Full.of, (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).2]
      congr 2
      rw [actOf_apply]; simp [runNum, ract]
    exact (red M P).symm.trans ((h o (whole eps T g fun F => (whole_share eps heps T hT g F).le)).trans (red M' P'))
  stays k j g P M R o := by
    have r := (all_iff eps heps (T g) (hT g) R.L R.hL (R.S o)).1 (R.all o)
    simp only [of_vec eps heps (T g) (hT g)]
    rw [← Finset.sum_div, ← Complex.re_sum]
    congr 2
    have : ∀ x, does (M.andThen eps heps (T g) (hT g) R).L ((M.andThen eps heps (T g) (hT g) R).S (finProdFinEquiv (o, x))) = does R.L (R.S o x) * does M.L (M.S o) := fun x => by
      show does (R.L * M.L) (through (R.S (finProdFinEquiv.symm (finProdFinEquiv (o, x))).1 (finProdFinEquiv.symm (finProdFinEquiv (o, x))).2)
        (M.S (finProdFinEquiv.symm (finProdFinEquiv (o, x))).1) [[]]) = _
      rw [Equiv.symm_apply_apply, does_through]
    simp only [this, ← mulVec_mulVec]
    generalize does M.L (M.S o) *ᵥ famNum P.1 = w
    have e : ∀ x, star (does R.L (R.S o x) *ᵥ w) ⬝ᵥ (does R.L (R.S o x) *ᵥ w) = star w ⬝ᵥ (((does R.L (R.S o x))ᴴ * does R.L (R.S o x)) *ᵥ w) := fun x => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    simp only [e]
    rw [← dotProduct_sum, ← sum_mulVec, r, one_mulVec]
  beside k g m P Q M := funext fun o => by
    have pr : ∀ K : Matrix (Fin g) (Fin g) ℂ, star (both K 1 *ᵥ famNum (besideIt P Q).1) ⬝ᵥ (both K 1 *ᵥ famNum (besideIt P Q).1) =
        (star (K *ᵥ famNum P.1) ⬝ᵥ (K *ᵥ famNum P.1)) * (star (famNum Q.1) ⬝ᵥ famNum Q.1) := fun K => by
      rw [dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
      simp only [Pi.star_apply, beside_num]
      rw [dotProduct, dotProduct, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.star_apply, star_mul']; ring
    have real : ∀ {l : ℕ} (v : Fin l → ℂ), star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := fun v => by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]
      exact (Complex.le_def.1 (dotProduct_star_self_nonneg v)).2.symm
    have q0 : (star (famNum Q.1) ⬝ᵥ famNum Q.1).re ≠ 0 := fun z => Q.2 (dotProduct_star_self_eq_zero.1 (by rw [real, z]; simp))
    have p1 : star (famNum (besideIt P Q).1) ⬝ᵥ famNum (besideIt P Q).1 = (star (famNum P.1) ⬝ᵥ famNum P.1) * (star (famNum Q.1) ⬝ᵥ famNum Q.1) := by
      have := pr 1; rwa [both_ones, one_mulVec, one_mulVec] at this
    rw [of_vec eps heps (T _) (hT _), of_vec eps heps (T _) (hT _)]
    show (star (does (M.L * 1) (branchOfBoth (M.S o) [[]]) *ᵥ _) ⬝ᵥ (does (M.L * 1) (branchOfBoth (M.S o) [[]]) *ᵥ _)).re / _ = _
    rw [does_alongside eps T, pr, p1, real (does M.L (M.S o) *ᵥ famNum P.1), real (famNum Q.1), real (famNum P.1), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
    rw [mul_div_mul_right _ _ q0]
  names _ _ _ _ _ _ := rfl
  nought _ _ _ _ _ h := h
  one _ _ P M := M.all (alone P)

end two_members

end APFSib.ClosingOnTheOccupant
