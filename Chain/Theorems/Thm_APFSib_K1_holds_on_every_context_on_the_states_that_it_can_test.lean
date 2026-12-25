/-
name: APFSib_K1_holds_on_every_context_on_the_states_that_it_can_test
title: K1 holds on every context on the states that it can test
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Two states are compared by the outputs that they have alike, which is a bill of a test of the context's own less half of the full bill. Nothing is asked of the context. This is K1 said of a context in its own terms, without its clauses on trials, and not the K1 of record 253.
 Proved here: count_eq, pairScore_eq, nothing_word, number_one, number_app, pairScore_is_run, score_adds, made_from_one, K1_on_every_context.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheComparisonOfTwoStatesByTheOutputsThatTheyHaveAlikeAndK1OnTheStatesThatAContextCanTest
import Theorems.Thm_APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
import Theorems.Thm_APFSib_What_one_run_of_the_contexts_own_reads_and_then_another_is_what_the_two_one_after_the_other_read
import Theorems.Thm_APFSib_A_context_with_the_common_knock_is_one_piece_exactly_when_it_meets_every_state_and_every_question_of_the_drawn_example_on_the_states_that_it_can_test
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Definitions.Def_APFSib_OneRunOfTheContextsOwnAfterAnother
import Definitions.Def_APFSib_TestsAndScoresAndSharesOnTheStatesThatAContextCanTestAndWhatItIsToMatchOnStatesOfOneDensity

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

open APFBuilder.K1Families APFBuilder.K1Bound APFAuditor.List273

open APFAuditor.Direct279 (joint reduced)

variable {n : ℕ} {F : Context n} {eps : ℝ}

theorem count_eq (P : List (Seen F)) (i : Rd n) : oriented (P.map Seen.reads) i = count P i := by simp [oriented, count, List.map_map, Function.comp_def]

theorem pairScore_eq (x y : Seen F) : pairScore eps x y = eps * APFSib.K1OnNRings.score (phases x.reads) (phases y.reads) := by
  rw [the_score_counts_what_is_read_alike]; unfold pairScore alikeAt alike; ring

theorem nothing_word : ract (nothing : Own F).word = 1 := by
  rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = ract [] from rfl]; exact one_matrix (F := F) fun x => by rw [← Own.does]; rfl

theorem number_one (x : Seen F) : number [x] = phases x.reads := by simp [number, famNum]

theorem number_app (P Q : List (Seen F)) : number (P ++ Q) = number P + number Q := by simp [number, famNum]

theorem pairScore_is_run (T : Tests' F) (e x : Seen F) : score eps T [e] [nothing] [x] = pairScore eps e x := by
  have o : runNum (words [(nothing : Own F)]) = 1 := by simp [words, runNum, nothing_word]
  rw [score_eq, o, number_one, number_one, pairScore_eq]; rfl

theorem score_adds (T : Tests' F) (S : List (Own F)) (E E' P P' : List (Seen F)) :
    score eps T (E ++ E') S P = score eps T E S P + score eps T E' S P ∧ score eps T E S (P ++ P') = score eps T E S P + score eps T E S P' := by
  simp only [score_eq, number_app]
  constructor <;> simp [twoEnded, star_add, add_dotProduct, mulVec_add, dotProduct_add] <;> ring

/-- a way back from any tested state: it is made from the state with every output marked -/
theorem made_from_one (x₀ : Seen F) (h₀ : x₀.reads = fun _ => true) (x : Seen F) : ∃ u : Own F, (Seen.go u x₀).reads = x.reads := by
  obtain ⟨t, ht⟩ := x.2
  obtain ⟨s, hs, b⟩ := every_hold_has_a_way_back F t.steps t.hold
  refine ⟨⟨s, hs⟩, ?_⟩
  exact (goes_by_the_reading ⟨s, hs⟩ (show F.reads x₀.1 = F.reads (F.run t.steps x.1) from (show F.reads x₀.1 = _ from h₀).trans ht.symm)).trans (b x.1)

/-- **K1 holds on every context,** on the states that it can test. Nothing is asked of the context -/
theorem K1_on_every_context (he : 0 < eps) (T : Tests' F) : K1 eps T := by
  have sums : ReadsSideBySide (pairScore eps (F := F)) (sumScore (pairScore eps)) := by
    refine ⟨fun e p => by simp [sumScore], fun L L' M => by simp [sumScore], fun L M M' => ?_⟩
    induction L with
    | nil => simp [sumScore]
    | cons e L ih => simp only [sumScore, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢; rw [ih]; ring
  have runs : ReadsSideBySide (pairScore eps (F := F)) fun E P => score eps T E [nothing] P :=
    ⟨fun e x => pairScore_is_run T e x, fun L L' M => (score_adds T _ L L' M []).1, fun L M M' => (score_adds T _ L [] M M').2⟩
  have j : ReadsSideBySide (pairScore eps (F := F)) fun E P => joint eps (oriented (E.map Seen.reads)) (oriented (P.map Seen.reads)) := by
    refine ⟨fun e p => ?_, fun L L' M => ?_, fun L M M' => ?_⟩
    · simp only [List.map_singleton]; rw [APFAuditor.Direct279.single, pairScore_eq]
    · simp [joint, oriented, add_mul, mul_add, Finset.sum_add_distrib]
    · simp [joint, oriented, mul_add, Finset.sum_add_distrib]
  have e : sumScore (pairScore eps (F := F)) = fun E P => joint eps (oriented (E.map Seen.reads)) (oriented (P.map Seen.reads)) := (one_score _).unique sums j
  have one := one_class_exactly_when_they_read_alike (Seen.reads (F := F)) (pairScore eps) he pairScore_eq
  have fam : ∀ E P : List (Seen F), sumScore (pairScore eps) E P = ∑ i, eps / 2 * ((count E i : ℝ) * (count P i : ℝ)) := fun E P => by
    rw [congrFun (congrFun e E) P]; simp only [joint, count_eq]
  have run : ∀ e x : Seen F, (standing (Seen.go (T.test e.reads) x)).card = (alikeAt e x).card := fun e x => by
    have h := pairScore_is_run (eps := 1) T e x
    have g : score 1 T [e] [nothing] [x] = net 1 (Seen.go (T.test e.reads) x) := by simp [score]; rfl
    rw [g, net, pairScore] at h
    have : ((standing (Seen.go (T.test e.reads) x)).card : ℝ) = (alikeAt e x).card := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := F.every fun _ => true
  let x₀ : Seen F := ⟨x, all_marked_is_tested hx⟩
  -- two families scored alike by both of them have the same counts
  have sep : ∀ P P' : List (Seen F), sumScore (pairScore eps) P P = sumScore (pairScore eps) P P' → sumScore (pairScore eps) P' P = sumScore (pairScore eps) P' P' → ∀ i, count P i = count P' i := fun P P' a b i => by
    rw [fam, fam] at a b
    have z : ∑ i, eps / 2 * (((count P i : ℝ) - count P' i) * ((count P i : ℝ) - count P' i)) = 0 := by
      have : ∀ i, eps / 2 * (((count P i : ℝ) - count P' i) * ((count P i : ℝ) - count P' i)) = (eps / 2 * ((count P i : ℝ) * count P i) - eps / 2 * ((count P i : ℝ) * count P' i)) -
          (eps / 2 * ((count P' i : ℝ) * count P i) - eps / 2 * ((count P' i : ℝ) * count P' i)) := fun i => by ring
      simp only [this]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, a, b, sub_self, sub_self, sub_self]
    have w := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (half_pos he).le (mul_self_nonneg _)).1 z i (Finset.mem_univ i)
    have := mul_self_eq_zero.1 ((mul_eq_zero.1 w).resolve_left (half_pos he).ne')
    exact_mod_cast sub_eq_zero.1 this
  have sym : ∀ E P : List (Seen F), sumScore (pairScore eps) E P = sumScore (pairScore eps) P E := fun E P => by
    rw [fam, fam]; exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, one, ⟨x₀, hx, fun y => ?_⟩, fun e x => ⟨run e x, pairScore_is_run T e x⟩, ⟨⟨x₀, ?_⟩, fun x => ?_⟩, fam, fun E P => congrFun (congrFun ((one_score _).unique runs sums) E) P, ?_, fun P P' => ?_⟩
  · have := APFAuditor.Paid278.paid (Q := Seen F) (W := Rd n) (fun x i => if x.reads i = true then (1 : ℝ) else -1) (half_pos he)
    have e' : (fun e x : Seen F => ∑ i, eps / 2 * ((if e.reads i = true then (1 : ℝ) else -1) * if x.reads i = true then (1 : ℝ) else -1)) = pairScore eps := by
      funext e x
      rw [← sums.member e x, fam]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : e.reads i <;> cases h' : x.reads i <;> simp [count, h, h']
    rw [e'] at this; exact this
  · obtain ⟨u, hu⟩ := made_from_one x₀ hx y
    exact ⟨u, (one _ _).1.2 hu⟩
  · have : (standing x₀).card = 2 * n := by simp [standing, show x₀.reads = fun _ => true from hx, mul_comm]
    rw [this]; push_cast; ring
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_univ _).trans (by simp [mul_comm])) he.le
  · rw [e]; exact (reduced eps he fun L : List (Seen F) => oriented (L.map Seen.reads)).1
  · obtain ⟨a, b⟩ := same_class_exactly_when_every_test_scores_alike (sumScore (pairScore eps (F := F))) P P'
    refine ⟨a.trans ⟨fun k => sep _ _ (k P) (k P'), fun k E => by rw [fam, fam]; simp only [k]⟩, b.trans ⟨fun k => sep _ _ ?_ ?_, fun k E => by rw [fam, fam]; simp only [k]⟩⟩
    · rw [sym P P']; exact k P
    · rw [sym P' P]; exact k P'

end APFSib.ItsOwnStates
