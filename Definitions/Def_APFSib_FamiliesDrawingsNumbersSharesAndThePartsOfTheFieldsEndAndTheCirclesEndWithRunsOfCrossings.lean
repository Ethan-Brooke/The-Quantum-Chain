/-
name: APFSib_FamiliesDrawingsNumbersSharesAndThePartsOfTheFieldsEndAndTheCirclesEndWithRunsOfCrossings
title: Families drawings numbers shares and the parts of the fields end and the circles end with runs of crossings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: words, paidBy, shareBy, takenBy, OneFormBy, familyOf, signsAt, drawingBy, numberBy, placeBy, allOnce, throughLink, actBy, crossingProcesses. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_The_K2_ends_on_whole_Gaussian_numbers_and_twice_any_of_them_is_the_number_of_a_family_drawn_in_modulators
import Theorems.Thm_APFSib_under_record_144_the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice_so_the_ring_knocks_and_heading_turns_generate_every_complex_map
import Theorems.Thm_APFSib_K2_on_tallies_read_on_Ss_raw_form_a_round_is_the_knock_runs_act_as_their_maps_and_clauses_7_9_and_11_hold_read_on_S
import Theorems.Thm_APFSib_the_far_ends_item_vi_at_the_ends_of_record_each_run_acts_on_the_occupants_densities_by_one_kraus_operator_and_the_K5_ends_relay_only_up_to_the_scale_two
import Theorems.Thm_APFBuilder_With_the_added_up_score_one_drawing_one_number_and_the_grid_hold_in_forms_and_so_do_the_fields_end_and_the_older_K5_end_on_two_held_rings
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Definitions.Def_APFSib_TheMatrixOfARunOnTheDataAndRunsOneAfterAnotherAndTheRunsThatTest
import Theorems.Thm_APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
import Theorems.Thm_APFSib_What_a_run_of_crossings_does_to_a_familys_number_is_one_matrix_that_the_crossings_settle_and_each_run_has_a_way_back_whose_matrix_is_the_adjoint

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open APFSib.TheMoverDrawn hiding reads

open scoped ComplexOrder

variable {n : ℕ}

/-- runs merged, as the results on the tree take them -/
noncomputable def words (S : List (DataRun n)) : List (List (RMove n)) := S.map DataRun.word

/-- what is paid, and what is returned, for a question made of crossings -/
noncomputable def paidBy (e : ℝ) (T : Outs n → DataRun n) (L : ℕ) (P : List (Outs n)) (S : List (DataRun n)) : ℝ := APFBuilder.AddedUp.paidAt e (testsOf T) L P (words S)

noncomputable def shareBy (e : ℝ) (T : Outs n → DataRun n) (L : ℕ) (P : List (Outs n)) (S : List (DataRun n)) : ℝ := APFBuilder.AddedUp.shareAt e (testsOf T) L P (words S)

/-- where merged crossings take a family -/
noncomputable def takenBy (S : List (DataRun n)) (P : List (Outs n)) : List (Outs n) := endsAfter (words S) P

/-- **Two families are one form,** for every question that may be asked by crossings -/
def OneFormBy (T : Outs n → DataRun n) (P P' : List (Outs n)) : Prop := ∀ (A S : List (DataRun n)) (L : ℕ) (h : 1 ≤ L ∧ (words S).length ≤ L),
  ItsOwnReverse (oneWithTheOtherTurnedOver (asked (testsOf T) ⟨(words A, L, words S), h⟩ P) (asked (testsOf T) ⟨(words A, L, words S), h⟩ P'))

/-- a family's members, by what their data read -/
noncomputable def familyOf (F : Finset (Settled' n)) : List (Outs n) := F.toList.map data

/-- a member's two signs at a ring, as one whole Gaussian number -/
def signsAt (x : Settled' n) (r : Fin n) : GaussianInt := ⟨signZ (data x (r, false)), signZ (data x (r, true))⟩

/-- a family's drawing: at each ring, how often each pair of outputs stands there -/
def drawingBy (F : Finset (Settled' n)) : Fin n × Bool × Bool → ℕ := fun v => (F.filter fun x => data x (v.1, false) = v.2.1 ∧ data x (v.1, true) = v.2.2).card

/-- a family's number, off its drawing -/
def numberBy (F : Finset (Settled' n)) : Fin n → GaussianInt := fun r => ∑ ab : Bool × Bool, (drawingBy F (r, ab) : GaussianInt) * ⟨signZ ab.1, signZ ab.2⟩

variable {d : ℕ}

/-- the place a run of hops reaches: the marks it leaves, and all that is one form with them for every question made of crossings -/
def placeBy (T : Outs (d + 1) → DataRun (d + 1)) (w : List (Fin d × Bool)) : Quot (OneFormBy T) := Quot.mk _ (marksOf w)

/-- every data ring's own line crossed once, and the reference's left alone -/
def allOnce (n : ℕ) : DataRun n := ⟨(List.finRange n).reverse.map fun r => Sum.inl r.succ, data_lines_keep _⟩

open APFSib.OnMarks (signsOf crossingOf) in
/-- a link, as the settled modulators it carries, and the merged crossings it is passed by: a data ring's own line, crossed as often as each output says -/
def throughLink (l : List MarkRing) : List (DataRun 1) := l.flatMap fun z => [own 0 (if outR z false then 2 else 0), own 0 (if outR z true then 3 else 1)]

/-- an event, as merged crossings -/
noncomputable def actBy (N L : ℕ) (E : List (List (DataRun n))) : Maps n := actOf N L (E.map words)

/-- the processes of the occupant's fragment: runs of crossings, each acting on a state's number by its matrix -/
noncomputable def crossingProcesses (n : ℕ) : APFTarget.Processes (APFSib.TheFarEndAtTheEnds.occupantFragment n) where
  Pr := DataRun n
  act u := (APFSib.TheFarEndAtTheEnds.occupantProcesses n).act u.word

end APFSib.DrawnOccupant
