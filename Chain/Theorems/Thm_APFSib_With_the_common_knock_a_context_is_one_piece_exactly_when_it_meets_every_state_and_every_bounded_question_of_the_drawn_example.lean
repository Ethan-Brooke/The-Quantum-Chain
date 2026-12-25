/-
name: APFSib_With_the_common_knock_a_context_is_one_piece_exactly_when_it_meets_every_state_and_every_bounded_question_of_the_drawn_example
title: With the common knock a context is one piece exactly when it meets every state and every bounded question of the drawn example
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A bounded question returns no more than the reference on any state. The argument with two half questions is Auditor 334's.
 Proved here: only_a_number_from_two, half_and_half, it_is_bounded, one_piece_exactly_when_it_meets_every_bounded_question.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
import Theorems.Thm_APFSib_Every_change_of_such_a_context_is_a_channel_in_the_sound_form_and_the_far_end_as_ruled_holds_of_it
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
import Definitions.Def_APFSib_TheChangesOfTheFragmentOfAContextOfTheClass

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

variable {n : ℕ} {F : Context n}

/-- what goes with every run and its way back, added, is a number -/
theorem only_a_number_from_two {K : Matrix (Fin n) (Fin n) ℂ} (two : ∀ w : List (RMove n), (ract w + (ract w)ᴴ) * K = K * (ract w + (ract w)ᴴ))
    (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) : ∃ c : ℂ, K = c • 1 := by
  obtain ⟨κ, _, hκ⟩ := knock
  refine spanning_makes_one_piece ((APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩) K fun w _ => ?_
  have x := two w
  have y := two (κ ++ w)
  rw [ract_app, hκ, smul_mul_assoc, Matrix.one_mul, conjTranspose_smul] at y
  have z : (2 : ℂ) • ract w = (ract w + (ract w)ᴴ) - Complex.I • (Complex.I • ract w + star Complex.I • (ract w)ᴴ) := by
    rw [smul_add, smul_smul, smul_smul, Complex.I_mul_I, show Complex.I * star Complex.I = 1 by simp, two_smul]
    simp
  have : ((2 : ℂ) • ract w) * K = K * ((2 : ℂ) • ract w) := by rw [z, Matrix.sub_mul, Matrix.mul_sub, x, smul_mul_assoc, y, mul_smul_comm]
  rw [smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) this

/-- one branch, of doing nothing and one run, against twice doing nothing: what it asks -/
theorem half_and_half (u : DataRun n) (w : List (RMove n)) (hu : u.mat = ract w) :
    backOf 1 2 ([[DrawnOccupant.nothing, u]].map DrawnOccupant.words) = (1 / 4 : ℂ) • ((2 : ℂ) • 1 + (ract w + (ract w)ᴴ)) := by
  have c : runNum (DrawnOccupant.words [DrawnOccupant.nothing, u]) = 1 + ract w := by
    rw [← Lines.num_eq, Lines.num_cons, Lines.num_cons, Lines.does_eq, Lines.does_eq, DrawnOccupant.mat_nothing.1, hu]; simp [Lines.num]
  rw [backOf]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c]
  rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ract_unitary, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul, add_zero]
  congr 1
  · push_cast; norm_num
  · abel

/-- and it is a question: it returns no more than the reference, on any state -/
theorem it_is_bounded {T' : Outs n → DataRun n} (hT' : MarksAll T') (u : DataRun n) (w : List (RMove n)) (hu : u.mat = ract w) (G : Lines.KeptApart n) :
    Lines.shareOf 1 T' 1 2 [[DrawnOccupant.nothing, u]] G.1 ≤ 1 := by
  rw [Lines.shareOf_eq hT']
  refine (APFBuilder.AddedUp.the_bills_say 1 one_pos _ (they_test hT') 1 2 le_rfl one_le_two _).1.2 ?_ (Lines.readState G)
  rw [half_and_half u w hu]
  have e : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 / 4 : ℂ) • ((2 : ℂ) • 1 + (ract w + (ract w)ᴴ)) = (1 / 4 : ℂ) • ((1 - ract w)ᴴ * (1 - ract w)) := by
    rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ract_unitary, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  rw [e]
  exact (posSemidef_conjTranspose_mul_self _).smul (by rw [Complex.le_def]; norm_num)

/-- **Exactly when, with bounded questions.** Given the common knock, a context is one piece exactly when it meets every state of the drawn example, and meets every question of it by a question of
its own with the same share on every state -/
theorem one_piece_exactly_when_it_meets_every_bounded_question (hn : 0 < n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) (T : Tests' F) {T' : Outs n → DataRun n} (hT' : MarksAll T') :
    OnePiece (holdsIn F) ↔ (∀ G' : Lines.KeptApart n, ∃ G : State F, densityOf G.1 = Lines.densityOf G'.1) ∧
      ∀ q' : Lines.Question 1 T', ∃ q : Question 1 T, ∀ (G : State F) (G' : Lines.KeptApart n), densityOf G.1 = Lines.densityOf G'.1 →
        shareOf 1 T q.N q.L q.E G.1 = Lines.shareOf 1 T' q'.N q'.L q'.E G'.1 := by
  constructor
  · intro op
    obtain ⟨st, ev⟩ := it_does_as_much hn ⟨knock, op⟩
    refine ⟨st, fun q' => ?_⟩
    obtain ⟨k, hk, M, h⟩ := ev 1 q'.N q'.L q'.hN q'.hL fun _ => q'.E
    have same := (h 0).shares 1 1 one_pos one_pos T T' hT'
    refine ⟨⟨q'.N, k * q'.L, M 0, q'.hN, Nat.mul_pos hk q'.hL, fun G => ?_⟩, same⟩
    obtain ⟨G', e⟩ := it_does_no_more.1 G
    rw [same G G' e]; exact q'.most G'
  · rintro ⟨st, all⟩ K hK
    refine only_a_number_from_two (fun w => ?_) knock
    obtain ⟨u, _, hu, _⟩ := DrawnOccupant.every_run_is_crossed w
    obtain ⟨q, e⟩ := all ⟨1, 2, [[DrawnOccupant.nothing, u]], le_rfl, one_le_two, it_is_bounded hT' u w hu⟩
    have b : backOf q.N q.L (q.E.map words) = backOf 1 2 ([[DrawnOccupant.nothing, u]].map DrawnOccupant.words) := by
      refine one_effect (effect_herm _ _ _) (effect_herm _ _ _) fun Z => ?_
      obtain ⟨Z', hZ'⟩ := Lines.every_state_is_read Z
      obtain ⟨G, hG⟩ := st Z'
      have r : Lines.densityOf Z'.1 = rho Z.1 := by rw [← hZ']; rfl
      have := e G Z' hG
      rw [share_is one_pos T q.hN q.hL, Lines.shareOf_eq hT', hG, r] at this
      rw [this, ← hZ']
      exact (APFBuilder.AddedUp.the_share_is_a_trace 1 one_pos _ (they_test hT') 1 2 le_rfl one_le_two _ (Lines.readState Z')).1
    have g := rests_goes_with_effects knock hK q.N q.L q.E
    rw [b, half_and_half u w hu, smul_mul_assoc, mul_smul_comm] at g
    have g' := smul_right_injective _ (show (1 / 4 : ℂ) ≠ 0 by norm_num) g
    rw [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one] at g'
    exact add_left_cancel g'

end APFSib.ItsOwnStates
