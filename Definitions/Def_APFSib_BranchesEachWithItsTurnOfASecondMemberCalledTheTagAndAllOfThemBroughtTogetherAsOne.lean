/-
name: APFSib_BranchesEachWithItsTurnOfASecondMemberCalledTheTagAndAllOfThemBroughtTogetherAsOne
title: Branches each with its turn of a second member called the tag and all of them brought together as one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: size, Tags, Tags.at, atTag, atIt, beside, withTag, together, oneFamily. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyPartedByHowOneOutputReads
import Definitions.Def_APFSib_TwoStatesWhoseRingsAllStandOneWayOrAsOftenAsNotOppositeToTheRingRecorded
import Theorems.Thm_APFSib_No_share_that_can_still_be_asked_for_sees_how_a_recorded_ring_stood_to_the_others_and_parting_a_family_by_how_an_output_reads_is_no_step_on_states
import Theorems.Thm_APFSib_Two_states_that_one_share_tells_apart_on_a_blank_page_are_told_apart_by_no_share_once_the_ring_they_share_is_recorded

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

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

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)}

/-- the size of a number: the sum of its squares -/
noncomputable def size {n : ℕ} (v : Fin n → ℂ) : ℝ := (star v ⬝ᵥ v).re

/-- **Tags.** A state of the second member to begin from, and for each branch a run of that member's own. No two of these leave it alike: their numbers have nothing in common -/
structure Tags {m : ℕ} (A : Context m) (c : ℕ) where
  start : Seen A
  turn : Fin c → Own A
  apart : ∀ j j', j ≠ j' → star (phases (Seen.go (turn j) start).reads) ⬝ᵥ phases (Seen.go (turn j') start).reads = 0

/-- how the tag stands after the turn of branch `j` -/
def Tags.at (t : Tags A c) (j : Fin c) : Seen A := Seen.go (t.turn j) t.start

variable (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1)

/-- a run of the tag's, done in the pair, and a run of the other member's -/
noncomputable def atTag (u : Own A) : Own C := (b.first u).choose

noncomputable def atIt (v : Own F) : Own C := (b.second v).choose

/-- the tag standing at `a`, and the member at `x` -/
noncomputable def beside (a : Seen A) (x : Seen F) : Seen C := ⟨(C.every (across a.reads x.reads)).choose, a_pair_is_tested b hA a x _ (C.every _).choose_spec⟩

/-- the branch `S` with the turn `u` of the tag: each of its runs, with that turn -/
noncomputable def withTag (u : Own A) (S : List (Own F)) : List (Own C) := S.map fun v => Own.andThen (atTag b u) (atIt b v)

/-- **all the branches as one branch,** each with its own turn of the tag -/
noncomputable def together (t : Tags A c) (S : Fin c → List (Own F)) : List (Own C) := (List.finRange c).flatMap fun j => withTag b (t.turn j) (S j)

/-- **all the families as one family,** each with the tag standing its own way -/
noncomputable def oneFamily (t : Tags A c) (P : Fin c → List (Seen F)) : List (Seen C) := (List.finRange c).flatMap fun k => (P k).map (beside b hA (t.at k))

end APFSib.ItsOwnStates.BranchTag
