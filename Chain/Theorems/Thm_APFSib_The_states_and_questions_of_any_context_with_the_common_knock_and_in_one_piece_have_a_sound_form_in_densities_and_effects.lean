/-
name: APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
title: The states and questions of any context with the common knock and in one piece have a sound form in densities and effects
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Each state is sent to its density, and each question to what it asks.
 Proved here: made_is_kept, the_sound_form.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_K5_holds_on_every_context_with_the_common_knock_and_in_one_piece_of_two_rings_or_more_for_every_event_of_its_own_runs_beside_a_reference_of_any_size
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_AnEventOfAContextsOwnRunsBesideAReferenceAndK5ForAContextOfTheClass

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

include hn c he in
theorem made_is_kept (p : Change eps T) (G : State F) : ∃ P ∈ made p.E G.1, number P ≠ 0 := by
  obtain ⟨P, hP, h⟩ := (a_change_carries_states_on p.N p.L p.hN p.hL (p.E.map words) ((APFBuilder.AddedUp.the_bills_say eps he _ T.ok p.N p.L p.hN p.hL _).2.1 (p.read hn c he T.ok).all) G.kept).1
  rw [show endsKept (p.E.map words) G.kept.1 = (made p.E G.1).map (List.map Seen.reads) from (made_reads _ _).symm] at hP
  obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
  exact ⟨P', hP', h⟩

theorem the_sound_form : APFTarget.ComplexSoundTarget (fragment T hn c he) (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨⟨sound T hn c he, AlgHom.id ℝ _, fun _ _ h => h, fun _ => ⟨_, rfl⟩, fun a => ⟨Complex.I • a, rfl⟩⟩⟩

end one

end APFSib.ItsOwnStates
