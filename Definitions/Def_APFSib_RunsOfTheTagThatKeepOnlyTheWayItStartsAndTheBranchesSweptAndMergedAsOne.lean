/-
name: APFSib_RunsOfTheTagThatKeepOnlyTheWayItStartsAndTheBranchesSweptAndMergedAsOne
title: Runs of the tag that keep only the way it starts and the branches swept and merged as one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: thenAll, bothWays, Sweep, partOf, sweptTogether, asOne. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TagsTurnedByHalfTurnsAndARingKeptSpareThatStandsSideways
import Theorems.Thm_APFSib_The_outputs_of_a_spare_ring_say_which_branch_ran_at_one_unit_a_ring_of_the_tag_and_under_the_strict_rule_no_run_of_the_two_members_own_that_may_still_be_done_turns_the_tag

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

open scoped ComplexOrder Kronecker

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

/-- one of `R` and then one of `S`, over all of both -/
def thenAll (R S : List (Own F)) : List (Own F) := S.flatMap fun v => R.map fun u => Own.andThen u v

variable (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1)

/-- the two ways the tag can stand, as one family -/
noncomputable def bothWays (t : Tags A 2) (P : List (Seen F)) : List (Seen C) := P.map (beside b hA (t.at 0)) ++ P.map (beside b hA (t.at 1))

/-- **A sweep of the tag:** runs of the tag's own that, merged, keep of a number only its part along the way `a` stands -/
structure Sweep {m : ℕ} {A : Context m} (a : Seen A) where
  runs : List (Own A)
  keeps : runNum (words runs) = vecMulVec (phases a.reads) (star (phases a.reads))

/-- the member's part of a number on the pair, along the way the tag stands at `a` -/
noncomputable def partOf (a : Seen A) (v : Fin (m * n) → ℂ) : Fin n → ℂ := fun r => ∑ i, star (phases a.reads i) * v (ringAt (i, r))

/-- **all the branches as one,** each with its tag, and the tag swept first -/
noncomputable def sweptTogether (t : Tags A c) (s : Sweep t.start) (S : Fin c → List (Own F)) : List (Own C) := thenAll (s.runs.map (atTag b)) (together b t S)

/-- the event's branches as one, with a tag that has as many turns or more -/
noncomputable def asOne (t : Tags A c) (s : Sweep t.start) (E : List (List (Own F))) (h : E.length ≤ c) : List (Own C) := sweptTogether b (t.few h) s E.get

end APFSib.ItsOwnStates.BranchTag
