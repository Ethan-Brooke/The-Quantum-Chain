/-
name: APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
title: The fragment of a context of the class and its sound form
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Question.read, Measurement.read, Change.read, fragment, sound. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_AnEventOfAContextsOwnRunsBesideAReferenceAndK5ForAContextOfTheClass
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_K5_holds_on_every_context_with_the_common_knock_and_in_one_piece_of_two_rings_or_more_for_every_event_of_its_own_runs_beside_a_reference_of_any_size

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

variable {m n : ℕ} {F : Context n} {eps : ℝ} {T : Tests' F}

section one

variable (hn : 0 < n) (c : InClass F) (he : 0 < eps) {t : Outs n → List (Hold n)} (ht : ∀ o, Tests (t o) o)

noncomputable def Question.read (q : Question eps T) : APFBuilder.AddedUp.Question eps t :=
  ⟨q.N, q.L, q.E.map words, q.hN, q.hL, fun K => by obtain ⟨G, h⟩ := any_state (T := T) hn c he ht K; rw [← h q.hN q.hL]; exact q.most G⟩

noncomputable def Measurement.read (M : Measurement eps T) : APFBuilder.AddedUp.Asked eps t :=
  ⟨M.k, M.N, M.L, fun o => (M.E o).map words, M.hN, M.hL, fun K => by
    obtain ⟨G, h⟩ := any_state (T := T) hn c he ht K
    exact (Finset.sum_congr rfl fun o _ => (h M.hN M.hL (M.E o)).symm).trans (M.all G)⟩

noncomputable def Change.read (p : Change eps T) : APFBuilder.AddedUp.Change eps t :=
  ⟨p.N, p.L, p.E.map words, p.hN, p.hL, fun K => by obtain ⟨G, h⟩ := any_state (T := T) hn c he ht K; rw [← h p.hN p.hL]; exact p.all G⟩

variable (T) in
/-- **the fragment of a context of the class** -/
noncomputable def fragment : APFTarget.Fragment where
  St := State F
  Ef := Question eps T
  Ms := Measurement eps T
  Out M := Fin M.k
  outFin _ := inferInstance
  effectOf M o := ⟨M.N, M.L, M.E o, M.hN, M.hL, fun G => by
    rw [shareOf_eq]; exact ((APFBuilder.AddedUp.fragment eps he T.lists T.ok).effectOf (M.read hn c he T.ok) o).most G.kept⟩
  weight G q := shareOf eps T q.N q.L q.E G.1

variable (T) in
/-- each state as its density, and each question as what it asks -/
noncomputable def sound : APFTarget.SoundRep (fragment T hn c he) where
  n := n
  ρ G := densityOf G.1
  e q := asks q.N q.L q.E
  effects_pos q := (APFBuilder.AddedUp.sound eps he _ T.ok).effects_pos (q.read hn c he T.ok)
  states_density G := (APFBuilder.AddedUp.sound eps he _ T.ok).states_density G.kept
  meas_sum M := (APFBuilder.AddedUp.sound eps he _ T.ok).meas_sum (M.read hn c he T.ok)
  weight_trace G q := (shareOf_eq eps T _ _ _ _).trans ((APFBuilder.AddedUp.sound eps he _ T.ok).weight_trace G.kept (q.read hn c he T.ok))

end one

end APFSib.ItsOwnStates
