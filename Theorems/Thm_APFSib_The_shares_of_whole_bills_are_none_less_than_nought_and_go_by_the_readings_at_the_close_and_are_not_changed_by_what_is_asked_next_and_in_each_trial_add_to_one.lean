/-
name: APFSib_The_shares_of_whole_bills_are_none_less_than_nought_and_go_by_the_readings_at_the_close_and_are_not_changed_by_what_is_asked_next_and_in_each_trial_add_to_one
title: The shares of whole bills are none less than nought and go by the readings at the close and are not changed by what is asked next and in each trial add to one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A trial begins from one family, not nought, and asks questions whose bills add to the whole. What is asked of the weights is defined here, and the shares are shown to meet it.
 Proved here: number_mat, mat_nil, mat_app, mat_cons, mat_thenAll, size_mat, still_size, together_sizes, of_sizes, together_of_many, together_of, arises_next, closes_number, some_is_live, the_share_is, shares_pos, shares_one, shares_close, next_of, shares_next, the_shares_are_a_how_often, a_quarter, a_run_that_turns.
note: Sib 704 and 705, passed by Auditor 341, 342 and 350. The limits are hers. The rules asked of the numbers are premises. Neither is installed, in the inputs or on the page, and Born is not derived. They are asked of every question, or of every trial and every follow-up, that the context has. Nought for every answer is allowed until the weights are asked to add to one, and a reading of the numbers as how often an answer comes is a further condition. Row 4363 is the older form and stays as it is. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TrialsAndTheWeightOfEachAnswerAndWhatIsAskedOfTheWeightsAtTheCloseAndAtTheNextQuestion
import Theorems.Thm_APFSib_If_chances_of_questions_asked_together_sum_to_one_and_equal_shares_have_equal_chances_then_the_chances_are_the_shares_and_neither_of_the_two_rules_is_enough_alone
import Theorems.Thm_APFSib_The_drawn_example_and_the_sixteen_are_in_the_class_and_two_of_the_sixteen_side_by_side_are_in_it_though_they_cannot_test_every_state
import Definitions.Def_APFSib_ChancesGivenToQuestionsAndTheTwoRulesAskedOfThemAndAnswersSettledBeforehand

set_option autoImplicit false

namespace APFSib.ItsOwnStates.WhatItHasToBe

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder Kronecker

open APFSib.ItsOwnStates.BranchTag APFSib.ItsOwnStates.Bell APFSib.ItsOwnStates.OneSentence

variable {n : ℕ} {F : Context n} {eps : ℝ} {T : Tests' F}

theorem number_mat (S : List (Own F)) (P : List (Seen F)) : number (after S P) = mat S *ᵥ number P := number_after S P

theorem mat_nil : mat ([] : List (Own F)) = 0 := by simp [mat, words, runNum]

theorem mat_app (S S' : List (Own F)) : mat (S ++ S') = mat S + mat S' := by simp [mat, words, runNum]

theorem mat_cons (u : Own F) (S : List (Own F)) : mat (u :: S) = ract u.word + mat S := runNum_words_cons u S

theorem mat_thenAll (R S : List (Own F)) : mat (thenAll R S) = mat S * mat R := by
  have one : ∀ v : Own F, mat (R.map fun u => Own.andThen u v) = ract v.word * mat R := fun v => by
    induction R with
    | nil => simp [mat_nil]
    | cons u R ih => rw [List.map_cons, mat_cons, mat_cons, ih, andThen_word, Matrix.mul_add]
  induction S with
  | nil => simp [thenAll, mat_nil]
  | cons v S ih => rw [show thenAll R (v :: S) = (R.map fun u => Own.andThen u v) ++ thenAll R S by simp [thenAll], mat_app, one, ih, mat_cons, Matrix.add_mul]

theorem size_mat (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : size (M *ᵥ v) = (star v ⬝ᵥ (Mᴴ * M) *ᵥ v).re := by
  rw [size, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem still_size (L : ℕ) (P : List (Seen F)) : size (number (after (List.replicate L nothing) P)) = (L : ℝ) ^ 2 * size (number P) := by
  rw [number_still, show (L : ℂ) = ((L : ℝ) : ℂ) by push_cast; rfl, size_smul]

theorem together_sizes (he : 0 < eps) {N L : ℕ} {κ : Type} [Fintype κ] {E : κ → List (Own F)} (h : Together eps T N L E) (P : List (Seen F)) : ∑ j, size (number (after (E j) P)) = N * (L : ℝ) ^ 2 * size (number P) := by
  have := h.2.2 P
  simp only [own_is_size] at this
  rw [← Finset.mul_sum, still_size] at this
  exact mul_left_cancel₀ he.ne' (this.trans (by ring))

theorem of_sizes {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {κ : Type} [Fintype κ] {E : κ → List (Own F)} (h : ∀ P : List (Seen F), ∑ j, size (number (after (E j) P)) = N * (L : ℝ) ^ 2 * size (number P)) : Together eps T N L E := by
  refine ⟨hN, hL, fun P => ?_⟩
  simp only [own_is_size]
  rw [← Finset.mul_sum, h, still_size]; ring

/-- to be asked together, it is enough that the squares of the matrices add to `N` times `L` squared -/
theorem together_of_many {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {κ : Type} [Fintype κ] (E : κ → List (Own F)) (h : ∑ j, (mat (E j))ᴴ * mat (E j) = ((N : ℂ) * (L : ℂ) ^ 2) • 1) : Together eps T N L E := by
  refine of_sizes hN hL fun P => ?_
  simp only [number_mat, size_mat]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, h, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, size]
  rw [show ((N : ℂ) * (L : ℂ) ^ 2) = (((N : ℝ) * (L : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

theorem together_of {L : ℕ} (hL : 1 ≤ L) {κ : Type} [Fintype κ] (E : κ → List (Own F)) (h : ∑ j, (mat (E j))ᴴ * mat (E j) = ((L : ℂ) ^ 2) • 1) : Together eps T 1 L E :=
  together_of_many le_rfl hL E (by rw [h, Nat.cast_one, one_mul])

/-- a trial carried on is a trial -/
theorem arises_next (he : 0 < eps) {ι : Type} {κ : ι → Type} [Fintype ι] [∀ o, Fintype (κ o)] {a : ι → List (Seen F)} {E : ∀ o, κ o → List (Own F)} {N L : ℕ} (h : Arises eps T a) (hE : ∀ o, Together eps T N L (E o)) :
    Arises eps T fun p : (Σ o, κ o) => after (E p.1 p.2) (a p.1) := by
  obtain ⟨P, N₀, L₀, M, hP, hM, e⟩ := h
  by_cases em : Nonempty ι
  · obtain ⟨o₀⟩ := em
    refine ⟨P, N * N₀, L * L₀, fun p => thenAll (M p.1) (E p.1 p.2), hP, of_sizes (Nat.mul_pos (hE o₀).1 hM.1) (Nat.mul_pos (hE o₀).2.1 hM.2.1) fun Q => ?_, fun p => by simp only [after_thenAll, e]⟩
    simp only [after_thenAll]
    rw [Fintype.sum_sigma]
    simp only [fun o => together_sizes he (hE o)]
    rw [← Finset.mul_sum, together_sizes he hM]; push_cast; ring
  · have := together_sizes he hM P
    rw [Finset.sum_eq_zero fun o _ => absurd ⟨o⟩ em] at this
    have l : (0 : ℝ) < L₀ := by exact_mod_cast hM.2.1
    have l' : (0 : ℝ) < N₀ := by exact_mod_cast hM.1
    have := size_pos hP
    exact absurd ‹(0 : ℝ) = _› (by positivity)

theorem closes_number {P Q : List (Seen F)} (h : closes P = closes Q) : number P = number Q := by
  have : ∀ P : List (Seen F), number P = ((closes P).map phases).sum := fun P => by simp [number, famNum, closes]
  rw [this, this, h]

/-- some answer is not nought -/
theorem some_is_live (he : 0 < eps) {ι : Type} [Fintype ι] {a : ι → List (Seen F)} (h : Arises eps T a) : 0 < ∑ o, size (number (a o)) := by
  obtain ⟨P, N, L, M, hP, hM, e⟩ := h
  simp only [e]; rw [together_sizes he hM]
  have := size_pos hP
  have : (0 : ℝ) < L := by exact_mod_cast hM.2.1
  have : (0 : ℝ) < N := by exact_mod_cast hM.1
  positivity

theorem the_share_is {ι : Type} [Fintype ι] (a : ι → List (Seen F)) (o : ι) : theShare ι a o = size (number (a o)) / ∑ o, size (number (a o)) := by rw [theShare, finsum_eq_sum_of_fintype]

theorem shares_pos (he : 0 < eps) : Pos eps T (theShare (F := F)) := fun ι _ a h o => by rw [the_share_is]; exact div_nonneg (size_nonneg _) (some_is_live he h).le

theorem shares_one (he : 0 < eps) : One eps T (theShare (F := F)) := fun ι _ a h => by simp only [the_share_is]; rw [← Finset.sum_div, div_self (some_is_live he h).ne']

theorem shares_close : Close eps T (theShare (F := F)) := fun ι κ _ _ e a a' _ _ h o => by
  rw [the_share_is, the_share_is, closes_number (h o)]; congr 1
  exact Fintype.sum_equiv e _ _ fun o => by rw [closes_number (h o)]

/-- anything that every trial carried on multiplies by one number, divided by its sum, keeps the next -/
theorem next_of (f : List (Seen F) → ℝ) (hf : ∀ (κ : Type) [Fintype κ] (E : κ → List (Own F)) (N L : ℕ), Together eps T N L E → ∀ P, ∑ j, f (after (E j) P) = N * (L : ℝ) ^ 2 * f P)
    {ι : Type} {κ : ι → Type} [Fintype ι] [∀ o, Fintype (κ o)] (a : ι → List (Seen F)) (E : ∀ o, κ o → List (Own F)) {N L : ℕ} (hE : ∀ o, Together eps T N L (E o)) (o : ι) :
    f (a o) / ∑ o, f (a o) = ∑ j, f (after (E o j) (a o)) / ∑ p : (Σ o, κ o), f (after (E p.1 p.2) (a p.1)) := by
  rw [← Finset.sum_div, Fintype.sum_sigma]
  simp only [fun o => hf (κ o) (E o) N L (hE o)]
  rw [← Finset.mul_sum]
  have l : (0 : ℝ) < L := by exact_mod_cast (hE o).2.1
  have l' : (0 : ℝ) < N := by exact_mod_cast (hE o).1
  rw [mul_div_mul_left _ _ (by positivity)]

theorem shares_next (he : 0 < eps) : Next eps T (theShare (F := F)) := fun ι κ _ _ a E N L h hE o => by
  simp only [the_share_is]
  exact next_of (fun P => size (number P)) (fun κ _ E N L h P => together_sizes he h P) a E hE o

theorem the_shares_are_a_how_often (he : 0 < eps) : IsHowOften eps T (theShare (F := F)) := ⟨⟨shares_pos he, shares_close, shares_next he⟩, shares_one he⟩

theorem a_quarter (b d : Bool) : ∃ e : ℕ, Complex.I ^ e = ph b d := by
  have h0 : Complex.I ^ 0 = 1 := pow_zero _
  have h1 : Complex.I ^ 1 = Complex.I := pow_one _
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  cases b <;> cases d <;> simp only [ph]
  all_goals first
    | exact ⟨0, h0⟩
    | exact ⟨1, h1⟩
    | exact ⟨2, h2⟩
    | exact ⟨3, h3⟩

section turning

variable (each : ∀ r, Has F (D r))

include each in
theorem a_run_that_turns (o : Outs n) : ∃ u : Own F, ract u.word = diagonal (phases o) := by
  choose e he using fun i : Fin n => a_quarter (o (i, false)) (o (i, true))
  obtain ⟨u, hu⟩ := has_turns each e
  refine ⟨u, hu.trans ?_⟩
  congr 1; funext i; rw [he]; rfl

end turning

end APFSib.ItsOwnStates.WhatItHasToBe
