/-
name: APFSEO_TheReadingMadeOfWholeWordsFromTheSeat
title: The reading made of whole words from the seat
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: cap, initial, output, wholeScore, result, counts. Each bill is of one word that starts at the seat.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheGreatestDrawOfATrialAndTheReadingMadeOfFourBills
import Theorems.Thm_APFSEO_Two_runs_from_one_middle_state_on_held_rings_one_with_a_crossing_put_in_end_in_different_channels_as_read_by_whole_trials_with_their_own_bills

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

noncomputable def cap (eps : NNReal) (g : ℕ) := eps * (2 * g : ℕ)

def initial : TwoRingStudy.Raw := fun _ => true

def output (l : List (Hold 2)) : TwoRingStudy.Raw := doneTo l initial

/-- A score obtained solely from the entire word at the seat. -/
noncomputable def wholeScore (eps : NNReal) (e : TwoRingStudy.Raw) (l : List (Hold 2)) : ℝ :=
  (calibration eps 2
    (resource 2 ⟨2,testWord (l ++ [toSeat e]) (greatest e (output l))⟩) : ℝ) -
    (cap eps 2 : ℝ) / 2

noncomputable def result (eps : NNReal) (l : List (Hold 2)) : Ket :=
  let r := wholeScore eps same [fromSeat same]
  ((⟨wholeScore eps same l,wholeScore eps (cknock same) l⟩ : ℂ) / (r : ℂ),
   (⟨wholeScore eps TwoRingStudy.opposite l,wholeScore eps (cknock TwoRingStudy.opposite) l⟩ : ℂ)
      / (r : ℂ))

def counts (l : List (Hold 2)) : Fin 4 → ℕ :=
  fun j => (greatest (four j) (output l)).card

end RingExperiment
