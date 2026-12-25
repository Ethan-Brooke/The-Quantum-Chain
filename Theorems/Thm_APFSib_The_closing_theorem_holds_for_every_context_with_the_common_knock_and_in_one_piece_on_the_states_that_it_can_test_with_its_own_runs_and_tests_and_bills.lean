/-
name: APFSib_The_closing_theorem_holds_for_every_context_with_the_common_knock_and_in_one_piece_on_the_states_that_it_can_test_with_its_own_runs_and_tests_and_bills
title: The closing theorem holds for every context with the common knock and in one piece on the states that it can test with its own runs and tests and bills
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The readout, the complex sound form, the far end as ruled, and every channel approached. The clauses on trials are left out. This is not the closing theorem of record 259.
 Proved here: andThen_word, pairState_reads, pairKept_reads, atFirst_mat, atSecond_mat, together_numbers, share_together, every_matrix, what_is_lost, the_closing_theorem_for_the_class.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoMembersTogetherAndWhatTheClosingTheoremSaysOfAContextOfTheClass
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
import Theorems.Thm_APFSib_Every_change_of_such_a_context_is_a_channel_in_the_sound_form_and_the_far_end_as_ruled_holds_of_it
import Theorems.Thm_APFSib_K1_holds_on_every_context_on_the_states_that_it_can_test
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
import Definitions.Def_APFSib_TheChangesOfTheFragmentOfAContextOfTheClass
import Definitions.Def_APFSib_TheComparisonOfTwoStatesByTheOutputsThatTheyHaveAlikeAndK1OnTheStatesThatAContextCanTest

set_option autoImplicit false

namespace APFSib.ItsOwnStates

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

open scoped ComplexOrder

variable {m n : ℕ} {eps : ℝ}

theorem andThen_word {F : Context n} (u v : Own F) : ract (Own.andThen u v).word = ract v.word * ract u.word := by
  rw [← ract_app]
  refine one_matrix (F := F) fun x => ?_
  rw [← Own.does]
  apply APFSib.K2OnTheOccupant.phases_tell_all
  rw [show F.run (Own.andThen u v).steps x = F.run v.steps (F.run u.steps x) from run_app _ _ x, v.does, u.does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does,
    a_run_does_what_its_matrix_does, ract_app, mulVec_mulVec]

section two

variable {A : Context m} {B : Context n} {C : Context (m * n)} (b : Both A B C) (a : InClass A) (a' : InClass B)

theorem pairState_reads (x : Seen A) (y : Seen B) : (pairState b a x y).reads = across x.reads y.reads := (C.every (across x.reads y.reads)).choose_spec

theorem pairKept_reads (G : List (List (Seen A))) (H : List (List (Seen B))) : readsOf (pairKept b a G H) = pairsKept (readsOf G) (readsOf H) := by
  have one : ∀ (P : List (Seen A)) (Q : List (Seen B)), (pairFam b a P Q).map Seen.reads = pairs (P.map Seen.reads) (Q.map Seen.reads) := fun P Q => by
    simp only [pairFam, pairs, List.map_flatMap, List.flatMap_map, List.map_map]
    exact List.flatMap_congr fun x _ => List.map_congr_left fun y _ => pairState_reads b a x y
  simp only [readsOf, pairKept, pairsKept, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun P _ => List.map_congr_left fun Q _ => one P Q

theorem atFirst_mat (u : Own A) : ract (atFirst b u).word = inFirst n (ract u.word) := (first_iff u _).1 (b.first u).choose_spec

theorem atSecond_mat (v : Own B) : ract (atSecond b v).word = inSecond m (ract v.word) := (second_iff v _).1 (b.second v).choose_spec

theorem together_numbers (E : List (List (Own A))) (E' : List (List (Own B))) :
    ((eventTogether b E E').map words).map runNum = (eventOfBoth (E.map words) (E'.map words)).map runNum := by
  have one : ∀ (u : Own A) (S' : List (Own B)), runNum (words (S'.map fun v => Own.andThen (atSecond b v) (atFirst b u))) = inFirst n (ract u.word) * inSecond m (runNum (words S')) := fun u S' => by
    induction S' with
    | nil => simp [words, runNum]
    | cons v S' ih =>
      rw [List.map_cons, runNum_words_cons, runNum_words_cons, ih, map_add, Matrix.mul_add, andThen_word, atFirst_mat, atSecond_mat]
  have two : ∀ (S : List (Own A)) (S' : List (Own B)), runNum (words (S.flatMap fun u => S'.map fun v => Own.andThen (atSecond b v) (atFirst b u))) = inFirst n (runNum (words S)) * inSecond m (runNum (words S')) := fun S S' => by
    induction S with
    | nil => simp [words, runNum]
    | cons u S ih =>
      have sp : ∀ X Y : List (Own C), runNum (words (X ++ Y)) = runNum (words X) + runNum (words Y) := fun X Y => by simp [words, runNum]
      rw [List.flatMap_cons, sp, one, ih, runNum_words_cons, map_add, Matrix.add_mul]
  simp only [eventTogether, eventOfBoth, List.map_flatMap, List.flatMap_map, List.map_map]
  refine List.flatMap_congr fun S _ => List.map_congr_left fun S' _ => ?_
  show runNum (words _) = runNum (branchOfBoth (words S) (words S'))
  rw [two, branchOfBoth, runNum_through, Lines.runNum_firsts, Lines.runNum_seconds]
  simp [runNum, ract]

variable (hm : 0 < m) (hn : 0 < n) (he : 0 < eps) (T : Tests' A) (T' : Tests' B) (Uo : Tests' C)

include he in
/-- the shares of both, by any tests -/
theorem share_together (q : Question eps T) (q' : Question eps T') (G : State C) {t : Outs (m * n) → List (Hold (m * n))} (ht : ∀ o, Tests (t o) o) :
    shareOf eps Uo (q.N * q'.N) (q.L * q'.L) (eventTogether b q.E q'.E) G.1 = APFBuilder.AddedUp.share eps t (q.N * q'.N) (q.L * q'.L) (eventOfBoth (q.E.map words) (q'.E.map words)) G.kept.1 := by
  have hN := Nat.mul_pos q.hN q'.hN
  have hL := Nat.mul_pos q.hL q'.hL
  rw [share_is he Uo hN hL, back_goes _ _ (together_numbers b q.E q'.E)]
  exact (APFBuilder.AddedUp.the_share_is_a_trace eps he t ht _ _ hN hL _ G.kept).1.symm

end two

variable {F : Context n}

/-- **the formal sums of its runs are all the matrices** -/
theorem every_matrix (hn : 0 < n) (c : InClass F) : Function.Surjective (matrixOf F) := by
  obtain ⟨k, en⟩ := c.enough hn
  rw [← LinearMap.range_eq_top, matrixOf, Finsupp.range_linearCombination, eq_top_iff, ← holds_span en]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u, hu⟩ := own_of hw
  exact ⟨u, hu⟩

/-- **and they lose exactly what no test of one state by another tells from nought** -/
theorem what_is_lost (hn : 0 < n) (c : InClass F) (he : 0 < eps) (T : Tests' F) (X : Own F →₀ ℝ) :
    matrixOf F X = 0 ↔ ∀ e x : Seen F, (X.sum fun u r => r * score eps T [e] [u] [x]) = 0 := by
  have s : ∀ e x : Seen F, (X.sum fun u r => r * score eps T [e] [u] [x]) = eps * twoEnded (number [x]) (number [e]) (matrixOf F X) := fun e x => by
    rw [matrixOf, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [score_eq, map_smul, show runNum (words [u]) = ract u.word by simp [words, runNum], smul_eq_mul]; ring
  refine ⟨fun h e x => by rw [s, h, map_zero, mul_zero], fun h => ?_⟩
  set M := matrixOf F X
  have z : ∀ e x : Seen F, twoEnded (number [x]) (number [e]) M = 0 := fun e x => (mul_eq_zero.1 ((s e x).symm.trans (h e x))).resolve_left he.ne'
  have cons : ∀ (x : Seen F) P, number (x :: P) = number [x] + number P := fun x P => number_app [x] P
  have nil : number ([] : List (Seen F)) = 0 := by simp [number, famNum]
  have two : ∀ (x y : Fin n → ℂ), twoEnded x y M = (star y ⬝ᵥ M *ᵥ x).re := fun _ _ => rfl
  have z1 : ∀ (e : Seen F) P, twoEnded (number P) (number [e]) M = 0 := fun e P => by
    induction P with
    | nil => rw [nil, two]; simp
    | cons x P ih => rw [cons, two, mulVec_add, dotProduct_add, Complex.add_re, ← two, ← two, z, ih, add_zero]
  have z2 : ∀ Q P : List (Seen F), twoEnded (number P) (number Q) M = 0 := fun Q P => by
    induction Q with
    | nil => rw [nil, two]; simp
    | cons e Q ih => rw [cons, two, star_add, add_dotProduct, Complex.add_re, ← two, ← two, z1, ih, add_zero]
  obtain ⟨k, hk, x₀, _, had⟩ := every_number_is_had hn c.knock c.onePiece
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have z3 : ∀ Q P : List (Outs n), (star (famNum Q) ⬝ᵥ M *ᵥ famNum P).re = 0 := fun Q P => by
    obtain ⟨S, hS⟩ := had P
    obtain ⟨S', hS'⟩ := had Q
    have := z2 (after S' [x₀]) (after S [x₀])
    rw [two, hS, hS', star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, show star (k : ℂ) * (k : ℂ) = (((k : ℝ) * k : ℝ) : ℂ) by simp, Complex.re_ofReal_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero k0 k0)
  have num : ∀ (a : Fin n) (x y : Bool), famNum (Joined.byItself a x y) = Pi.single a (2 * ph x y) := Joined.number_by_itself
  have form : ∀ (a b : Fin n) (c d : ℂ), star (Pi.single a c : Fin n → ℂ) ⬝ᵥ M *ᵥ Pi.single b d = star c * M a b * d := fun a b c d => by
    rw [mulVec_single, ← Pi.single_star, single_dotProduct]; simp [mul_assoc]
  ext a b
  have r := z3 (Joined.byItself a false false) (Joined.byItself b false false)
  have i := z3 (Joined.byItself a false false) (Joined.byItself b false true)
  rw [num, num, form] at r i
  simp [ph] at r i
  refine Complex.ext ?_ ?_ <;> simp <;> linarith

theorem the_closing_theorem_for_the_class (hn : 0 < n) (c : InClass F) (he : 0 < eps) (T : Tests' F) : Closing F hn c eps he T := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  let T₀ := fun g : ℕ => testsOf (DrawnOccupant.such_tests_are_drawn (n := g)).choose
  have t₀ : ∀ (g : ℕ) (o : Outs g), Tests (T₀ g o) o := fun g => they_test (DrawnOccupant.such_tests_are_drawn (n := g)).choose_spec
  obtain ⟨_, _, _, _, q, _⟩ := APFSib.TheMoverDrawn.the_closing_theorem_by_crossings ⟨eps, he.le⟩ (fun g => ⟨eps, he.le⟩ * (2 * g : ℕ)) (fun g => le_rfl) he T₀ t₀
  exact
    { bills := fun e x u => mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_univ _).trans (by simp [mul_comm])) he.le
      readout := ⟨every_matrix hn c, what_is_lost hn c he T⟩
      sound_form := the_sound_form hn c he
      questions := fun p => (q n).1 (p.read hn c he (t₀ n))
      changes_are_channels := every_change_is_a_channel hn c he
      far_end := the_far_end hn c he
      channels := fun _ K hK ε hε => every_channel_is_approached hn c he K hK ε hε }

end APFSib.ItsOwnStates
