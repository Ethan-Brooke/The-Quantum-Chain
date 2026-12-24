/-
name: APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
title: The fragment made of the drawn form and its two members together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Question.read, Measurement.read, Change.read, drawnFragment, drawnSound, questionOfBoth, drawnTogether. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_AnEventOfMergedRunsAndWhatItReturnsBesideAReferenceAndK5InLinesCrossed
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_K5_holds_in_lines_crossed_where_what_an_event_does_beside_a_reference_is_one_map_keeps_what_is_positive_and_returns_a_share_of_whole_bills_that_is_a_trace

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.DrawnOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open scoped ComplexOrder

variable {m n : ℕ} {eps : ℝ}

section

variable {T : Outs n → DataRun n} (hT : MarksAll T)

/-- a question, a measurement and a change made of crossings, as the tree's -/
noncomputable def Question.read (q : Question eps T) : APFBuilder.AddedUp.Question eps (testsOf T) :=
  ⟨q.N, q.L, q.E.map words, q.hN, q.hL, fun F => by obtain ⟨F', rfl⟩ := every_state_is_read F; rw [← share_read hT]; exact q.most F'⟩

noncomputable def Measurement.read (M : Measurement eps T) : APFBuilder.AddedUp.Asked eps (testsOf T) :=
  ⟨M.k, M.N, M.L, fun o => (M.E o).map words, M.hN, M.hL, fun F => by obtain ⟨F', rfl⟩ := every_state_is_read F; simp only [← share_read hT]; exact M.all F'⟩

noncomputable def Change.read (p : Change eps T) : APFBuilder.AddedUp.Change eps (testsOf T) :=
  ⟨p.N, p.L, p.E.map words, p.hN, p.hL, fun F => by obtain ⟨F', rfl⟩ := every_state_is_read F; rw [← share_read hT]; exact p.all F'⟩

end

/-- **the fragment of the drawn form** -/
noncomputable def drawnFragment (eps : ℝ) (he : 0 < eps) (T : Outs n → DataRun n) (hT : MarksAll T) : APFTarget.Fragment where
  St := KeptApart n
  Ef := Question eps T
  Ms := Measurement eps T
  Out M := Fin M.k
  outFin _ := inferInstance
  effectOf M o := ⟨M.N, M.L, M.E o, M.hN, M.hL, fun F => by
    rw [share_read hT]; exact ((APFBuilder.AddedUp.fragment eps he (testsOf T) (they_test hT)).effectOf (M.read hT) o).most (readState F)⟩
  weight F q := shareOf eps T q.N q.L q.E F.1

/-- each state as its density, and each question as what it asks -/
noncomputable def drawnSound (eps : ℝ) (he : 0 < eps) (T : Outs n → DataRun n) (hT : MarksAll T) : APFTarget.SoundRep (drawnFragment eps he T hT) where
  n := n
  ρ F := densityOf F.1
  e q := asks q.N q.L q.E
  effects_pos q := by rw [asks_eq]; exact (APFBuilder.AddedUp.sound eps he _ (they_test hT)).effects_pos (q.read hT)
  states_density F := (APFBuilder.AddedUp.sound eps he _ (they_test hT)).states_density (readState F)
  meas_sum M := by
    have := (APFBuilder.AddedUp.sound eps he _ (they_test hT)).meas_sum (M.read hT)
    refine (Finset.sum_congr rfl fun o _ => ?_).trans this
    exact asks_eq _ _ _
  weight_trace F q := by
    rw [asks_eq]
    exact (share_read hT _ _ _ F).trans ((APFBuilder.AddedUp.sound eps he _ (they_test hT)).weight_trace (readState F) (q.read hT))

section

variable (he : 0 < eps) (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g))

noncomputable def questionOfBoth (q : Question eps (T m)) (q' : Question eps (T n)) : Question eps (T (m * n)) :=
  ⟨q.N * q'.N, q.L * q'.L, both' q.E q'.E, Nat.mul_pos q.hN q'.hN, Nat.mul_pos q.hL q'.hL, fun F => by
    rw [share_twin (hT _) he (Nat.mul_pos q.hN q'.hN) (Nat.mul_pos q.hL q'.hL) (both_numbers q.E q'.E) F]
    exact (APFBuilder.AddedUp.questionOfBoth eps he (fun g => testsOf (T g)) (fun g => they_test (hT g)) (q.read (hT m)) (q'.read (hT n))).most (readState F)⟩

/-- the two members, each with its own fragment, and the context they share -/
noncomputable def drawnTogether (m n : ℕ) : APFTarget.Composite where
  A := drawnFragment eps he (T m) (hT m)
  B := drawnFragment eps he (T n) (hT n)
  AB := drawnFragment eps he (T (m * n)) (hT (m * n))
  pairSt F G := ⟨pairKept F.1 G.1, pair_is_kept F G⟩
  pairEf q q' := questionOfBoth he T hT q q'

end

end APFSib.Lines
