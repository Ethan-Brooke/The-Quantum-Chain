/-
name: APFSib_The_older_far_end_and_the_older_fragment_hold_in_lines_crossed_on_the_occupant_drawn_in_marks
title: The older far end and the older fragment hold in lines crossed on the occupant drawn in marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 r13 and r14 of the list of twenty.
 Proved here: r13_the_far_end, r14_the_fragment_with_runs_of_crossings.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheSoundFormOfTheOlderFragmentWithRunsOfCrossings
import Theorems.Thm_APFSib_Twelve_more_results_hold_in_lines_crossed_among_them_one_drawing_one_form_and_one_number_one_form_and_the_grid_and_the_older_K1_K2_and_K5
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
import Theorems.Thm_APFSib_The_closing_theorem_holds_in_lines_crossed_and_its_six_items_hold_together_on_one_choice_of_tests
import Definitions.Def_APFSib_OneFormDrawnAHeadingTurnWholeNumbersAndEventsInLinesCrossed
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
import Definitions.Def_APFSib_WhatTheClosingTheoremSaysOfTheDrawnFormInLinesCrossed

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

/-- **13. The far end on the data rings.** What runs generate is every complex map. The fragment made of them has the far end's sound form, its effects are exactly the positive
contractions, and every family of them that sums to the unit is one of its measurements. -/
theorem r13_the_far_end (hn : 0 < n) :
    Algebra.adjoin ℝ (Set.range (does (n := n))) = ⊤ ∧ APFTarget.SoundTarget (runFragment n) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, (∃ x : RunEf n, x.1 = E) ↔ APFTarget.PosContraction E) ∧
      (∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → ∑ i, Es i = 1 →
        ∃ (m : RunMs n) (σ : Fin m.1 ≃ Fin k), ∀ o, (m.2.1 o).1 = Es (σ o)) := by
  obtain ⟨_, _, b, c⟩ := end_13_the_far_end hn
  refine ⟨runs_generate n hn, ⟨runSound n⟩, fun E => ⟨fun ⟨x, h⟩ => (b E).1 ⟨toOld x, (toOld_is x).trans h⟩, fun h => ?_⟩, fun k Es h1 h2 => ?_⟩
  · obtain ⟨x, hx⟩ := (b E).2 h
    obtain ⟨y, hy⟩ := toNew hn x
    exact ⟨y, hy.trans hx⟩
  · obtain ⟨⟨m, F, hF⟩, σ, h⟩ := c k Es h1 h2
    choose y hy using fun o => toNew hn (F o)
    exact ⟨⟨m, y, (Finset.sum_congr rfl fun o _ => hy o).trans hF⟩, σ, fun o => (hy o).trans (h o)⟩

/-- **14. The fragment, with runs of crossings for its processes,** meets items (i) to (iv) and (vi). -/
theorem r14_the_fragment_with_runs_of_crossings : ∃ R : APFTarget.SoundRep (runFragment n), APFTarget.ProcessRep R (runsAct n) := by
  refine ⟨runSound n, fun u => ⟨1, fun _ => does (n := n) u, ?_, fun s => ?_⟩⟩
  · simp only [Fin.sum_univ_one]; exact does_unitary (n := n) u
  · simp only [Fin.sum_univ_one]; exact APFSib.TheFarEndAtTheEnds.a_run_carries_a_numbers_density_to_its_conjugate (does (n := n) u) s.1

end APFSib.Lines
