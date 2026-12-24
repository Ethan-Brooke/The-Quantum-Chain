/-
name: APFSEO_TheHoldCheckForTheWholeWordOnTheKeptReadingsOfTheTwoRings
title: The hold check for a whole word on two rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO 004, 23 December 2026. Research under record 196. Record 271, Sib 684, Auditor 314, Builder 672.
status: DEFINITION.
statement: The check reads the initial book and the finite list of instructions. It uses the fixed hold on all possible readings.
note: Original words and the rebuilt pair, rows 4805, 4810, 4811 and 4813. Admission does not identify the prices of two runs.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
 The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_What_the_original_pair_allows_tells_everything_the_rebuilt_pair_does_and_more_for_one_question_of_the_reference_rings_two_outputs_shows_the_common_turn
import Definitions.Def_APFSib_AStepThatWipesEveryRecordAndOneThatARecordStopsAndOneThatLeavesAloneWhateverIsKept

set_option autoImplicit false

namespace APFSEO.Kept004

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation WireCheck APFSib.AnyStep

open APFMark.Inside LawsOfForm

abbrev runs (m : Made) := (leavingAlone m).R

abbrev test (m : Made) (e : NNReal) (C : ℕ → NNReal) :=
  Cont (runs m) resource (calibration e) C 1

/-- The question about a hold is independent of the current assignment. -/
def intact (B : Book) (h : Hold 2) : Prop :=
  ∀ p ∈ B, ∀ o : PairState, relative (h.act o) p = relative o p

def passBook : Book → List (Fr 1 1) → Prop
  | _, [] => True
  | B, .hold h :: l => intact B h ∧ passBook B l
  | B, .draw p :: l => passBook (insert p B) l

/-- Test the book once. The old comparison already tests all the actual draws. -/
def scan : Book → List (Fr 1 1) → Bool
  | _, [] => true
  | B, .hold h :: l =>
      decide (∀ p ∈ B, ∀ o : PairState, relative (h.act o) p = relative o p) && scan B l
  | B, .draw p :: l => scan (insert p B) l

def preflight (l : List (Fr 1 1)) : Question := fun B _ => scan B l

noncomputable def checked (l : List (Fr 1 1)) : W :=
  withCheck (preflight l) 1 (program l)

noncomputable def givenBook (B : Book) (l : List (Fr 1 1)) : W :=
  checkThen (preflight l B) (translate B l)

def probeList : List (Fr 1 1) := [.draw (0,false), .hold exchangeHold]

end APFSEO.Kept004
