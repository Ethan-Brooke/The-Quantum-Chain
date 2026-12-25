/-
name: APFSib_TwoMembersTogetherAndWhatTheClosingTheoremSaysOfAContextOfTheClass
title: Two members together and what the closing theorem says of a context of the class
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: pairState, pairFam, pairKept, atFirst, atSecond, eventTogether, matrixOf, Closing. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
import Definitions.Def_APFSib_TheChangesOfTheFragmentOfAContextOfTheClass
import Definitions.Def_APFSib_TheComparisonOfTwoStatesByTheOutputsThatTheyHaveAlikeAndK1OnTheStatesThatAContextCanTest
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
import Theorems.Thm_APFSib_Every_change_of_such_a_context_is_a_channel_in_the_sound_form_and_the_far_end_as_ruled_holds_of_it
import Theorems.Thm_APFSib_K1_holds_on_every_context_on_the_states_that_it_can_test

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

section two

variable {A : Context m} {B : Context n} {C : Context (m * n)} (b : Both A B C) (a : InClass A) (a' : InClass B)

/-- a state of the pair that reads one of each -/
noncomputable def pairState (x : Seen A) (y : Seen B) : Seen C := ⟨(C.every (across x.reads y.reads)).choose, a_pair_is_tested b a.knock x y _ (C.every _).choose_spec⟩

noncomputable def pairFam (P : List (Seen A)) (Q : List (Seen B)) : List (Seen C) := P.flatMap fun x => Q.map (pairState b a x)

noncomputable def pairKept (G : List (List (Seen A))) (H : List (List (Seen B))) : List (List (Seen C)) := G.flatMap fun P => H.map (pairFam b a P)

noncomputable def atFirst (u : Own A) : Own C := (b.first u).choose

noncomputable def atSecond (v : Own B) : Own C := (b.second v).choose

/-- the two members' events, asked together: each branch of the one with each of the other -/
noncomputable def eventTogether (E : List (List (Own A))) (E' : List (List (Own B))) : List (List (Own C)) :=
  E.flatMap fun S => E'.map fun S' => S.flatMap fun u => S'.map fun v => Own.andThen (atSecond b v) (atFirst b u)

variable (hm : 0 < m) (hn : 0 < n) (he : 0 < eps) (T : Tests' A) (T' : Tests' B) (Uo : Tests' C)

end two

variable {F : Context n}

/-- the matrix of a formal sum of the context's own runs -/
noncomputable def matrixOf (F : Context n) : (Own F →₀ ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := Finsupp.linearCombination ℝ fun u : Own F => ract u.word

/-- **The closing theorem for a context of the class,** on the states that it can test, with its own runs, tests and bills -/
structure Closing (F : Context n) (hn : 0 < n) (c : InClass F) (eps : ℝ) (he : 0 < eps) (T : Tests' F) : Prop where
  /-- a test after any run draws as many outputs as stand marked, for `ε` each, and never more than the whole -/
  bills : ∀ (e x : Seen F) (u : Own F), eps * (standing (Seen.go (T.test e.reads) (Seen.go u x))).card ≤ eps * (2 * n)
  readout : Function.Surjective (matrixOf F) ∧ ∀ X, matrixOf F X = 0 ↔ ∀ e x : Seen F, (X.sum fun u r => r * score eps T [e] [u] [x]) = 0
  sound_form : APFTarget.ComplexSoundTarget (fragment T hn c he) (Matrix (Fin n) (Fin n) ℂ)
  questions : ∀ q : Question eps T, CompletelyPositive (act q.N q.L q.E) ∧ ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q.PosSemidef → ((act q.N q.L q.E Q).trace).re ≤ Q.trace.re
  changes_are_channels : APFTarget.ProcessRep (sound T hn c he) (changes T hn c he)
  far_end : APFTarget.StrongTargetAsRuled (fragment T hn c he) (changes T hn c he)
  channels : ∀ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ p : Change eps T, ∀ G : State F, ∀ a b, ‖densityOf (made p.E G.1) a b - (∑ i, K i * densityOf G.1 * (K i)ᴴ) a b‖ < ε

end APFSib.ItsOwnStates
