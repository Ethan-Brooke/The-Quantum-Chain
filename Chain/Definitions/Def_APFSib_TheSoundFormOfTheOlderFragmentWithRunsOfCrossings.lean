/-
name: APFSib_TheSoundFormOfTheOlderFragmentWithRunsOfCrossings
title: The sound form of the older fragment with runs of crossings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: runSound. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_OneFormDrawnAHeadingTurnWholeNumbersAndEventsInLinesCrossed
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
import Definitions.Def_APFSib_WhatTheClosingTheoremSaysOfTheDrawnFormInLinesCrossed
import Theorems.Thm_APFSib_Twelve_more_results_hold_in_lines_crossed_among_them_one_drawing_one_form_and_one_number_one_form_and_the_grid_and_the_older_K1_K2_and_K5
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
import Theorems.Thm_APFSib_The_closing_theorem_holds_in_lines_crossed_and_its_six_items_hold_together_on_one_choice_of_tests

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

variable {d : ℕ}

open APFSib.TheFarEndAtTheEnds in
/-- each state as its number with itself, and each effect as its own matrix -/
noncomputable def runSound (n : ℕ) : APFTarget.SoundRep (runFragment n) where
  n := n
  ρ s := APFSib.TheFarEndAtTheEnds.densityOf s.1
  e x := x.1
  effects_pos x := toOld_is x ▸ an_effect_of_the_occupant_is_a_positive_contraction (toOld x)
  states_density s := the_density_of_a_number_of_size_one_is_a_density ⟨s.1, s.2⟩
  meas_sum m := m.2.2
  weight_trace s x := by
    show twoEnded s.1 s.1 x.1 = (APFTarget.tr (APFSib.TheFarEndAtTheEnds.densityOf s.1 * x.1)).re
    rw [the_trace_of_a_numbers_density_against_a_matrix_is_its_form]; rfl

end APFSib.Lines
