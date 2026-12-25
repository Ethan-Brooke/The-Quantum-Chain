/-
name: APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
title: A state is tested when a hold of the contexts own leaves every output marked and that goes by the reading alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 So the states that a context can test are settled by what they read, and all marked is one of them.
 Proved here: run_app, goes_by_the_reading, tested_by_the_reading, all_marked_is_tested, rho_times, outer_is, only_a_number.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples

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

variable {n : ℕ} (F : Context n)

variable {F}

theorem run_app (a b : List F.Step) (x : F.X) : F.run (a ++ b) x = F.run b (F.run a x) := by simp [Context.run]

/-- what is read after goes by what is read before -/
theorem goes_by_the_reading (u : Own F) {x y : F.X} (e : F.reads x = F.reads y) : F.reads (F.run u.steps x) = F.reads (F.run u.steps y) := by rw [u.does, u.does, e]

theorem tested_by_the_reading {x y : F.X} (e : F.reads x = F.reads y) (h : Tested F x) : Tested F y := by
  obtain ⟨u, hu⟩ := h; exact ⟨u, by rw [← goes_by_the_reading u e, hu]⟩

theorem all_marked_is_tested {x : F.X} (h : F.reads x = fun _ => true) : Tested F x := ⟨nothing, h⟩

theorem rho_times {c : ℝ} (hc : c ≠ 0) {A B : List (List (Outs n))} (h : outerOf A = (c : ℂ) • outerOf B) : rho A = rho B := by
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  rw [rho, rho, h, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm (c : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem outer_is (K : Kept n) : outerOf K.1 = ((outerOf K.1).trace.re : ℂ) • rho K.1 := by
  rw [rho, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (outerOf_big K.2).ne'), one_smul]

/-- what goes with the effect of every question of the drawn example is a number -/
theorem only_a_number {K : Matrix (Fin n) (Fin n) ℂ} (eff : ∀ E' : Lines.Ev n, backOf 1 1 (E'.map DrawnOccupant.words) * K = K * backOf 1 1 (E'.map DrawnOccupant.words))
    (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) : ∃ c : ℂ, K = c • 1 := by
  have full := (APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩
  obtain ⟨κ, _, hκ⟩ := knock
  -- one branch, of doing nothing and one run, has the effect 2 + W + W*
  have two : ∀ w : List (RMove n), (ract w + (ract w)ᴴ) * K = K * (ract w + (ract w)ᴴ) := fun w => by
    obtain ⟨u, _, hu, _⟩ := DrawnOccupant.every_run_is_crossed w
    have a := eff [[DrawnOccupant.nothing, u]]
    have b : backOf 1 1 ([[DrawnOccupant.nothing, u]].map DrawnOccupant.words) = (2 : ℂ) • 1 + (ract w + (ract w)ᴴ) := by
      have c : runNum (DrawnOccupant.words [DrawnOccupant.nothing, u]) = 1 + ract w := by
        rw [← Lines.num_eq, Lines.num_cons, Lines.num_cons, Lines.does_eq, Lines.does_eq, DrawnOccupant.mat_nothing.1, hu]; simp [Lines.num]
      rw [backOf]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c]
      rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ract_unitary, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul]
      simp; abel
    rw [b, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one] at a
    exact add_left_cancel a
  refine spanning_makes_one_piece full K fun w _ => ?_
  have x := two w
  have y := two (κ ++ w)
  rw [ract_app, hκ, smul_mul_assoc, Matrix.one_mul, conjTranspose_smul] at y
  have z : (2 : ℂ) • ract w = (ract w + (ract w)ᴴ) - Complex.I • (Complex.I • ract w + star Complex.I • (ract w)ᴴ) := by
    rw [smul_add, smul_smul, smul_smul, Complex.I_mul_I, show Complex.I * star Complex.I = 1 by simp, two_smul]
    simp
  have : ((2 : ℂ) • ract w) * K = K * ((2 : ℂ) • ract w) := by rw [z, Matrix.sub_mul, Matrix.mul_sub, x, smul_mul_assoc, y, mul_smul_comm]
  rw [smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) this

end APFSib.ItsOwnStates
