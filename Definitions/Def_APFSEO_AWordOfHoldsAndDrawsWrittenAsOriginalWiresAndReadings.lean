/-
name: APFSEO_AWordOfHoldsAndDrawsWrittenAsOriginalWiresAndReadings
title: A word of holds and draws written as original wires and readings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: emit, Book, guardFor, wires, translate. The set of draws made so far is fixed by the word.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AQuestionOfTheFourOutputsPutOnAListedCell
import Definitions.Def_APFSEO_ClearPlacesAndRingsWhoseTwoOutputsAgree
import Theorems.Thm_APFSEO_Any_yes_or_no_question_of_the_four_outputs_is_asked_by_one_wire_and_one_reading_of_a_listed_cell_and_the_word_goes_on_exactly_when_the_answer_is_yes
import Theorems.Thm_APFSEO_On_the_original_pair_no_word_reaches_the_half_and_half_stage_from_clear_places_without_a_record_whatever_the_states_on_the_way

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside

def emit {g : ℕ} : List (Fr g g) → Word Fr g g
  | [] => .nil g
  | f :: l => .cons f (emit l)

abbrev Book := Finset (Rd 1)

def guardFor (B : Book) (h : Hold 2) (o : PairState) : Bool :=
  decide (∀ p ∈ B, relative (h.act o) p = relative o p)

noncomputable def wires (h : Hold 2) : List Wire2 :=
  Classical.choose (every_hold_is_run_by_the_original_wires h)

/-- The set of already attempted draws is fixed by the preceding instructions on every
    successful prefix. It is used to compile the next question, never to inspect the input. -/
noncomputable def translate : Book → List (Fr 1 1) → W
  | _, [] => .nil G
  | B, .hold h :: l => checkThen (guardFor B h) (prepend (wires h) (translate B l))
  | B, .draw p :: l => checkThen (fun o => relative o p) (translate (insert p B) l)

end WireCheck
