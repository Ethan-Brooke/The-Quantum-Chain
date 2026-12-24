/-
name: APFSib_TwoMembersOfOneContextTogetherWithAllowedRunsAlone
title: Two members of one context together with allowed runs alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: togetherG. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open
import Theorems.Thm_APFBuilder_With_the_added_up_score_K3_holds_in_forms_with_the_circle_exact_and_at_any_numbers_the_two_ended_score_is_the_bills_and_no_more
import Definitions.Def_APFSib_K1OnTalliesTheScoreOnTheRealSpanOfTalliesNumbersTheReadingAcrossTheKnockTheClassesRunsMakeFromOneRingAndTheWordScoreReadOnTallies
import Mathlib.GroupTheory.Perm.Sign
import Definitions.Def_APFSib_RunsWhoseExchangesAreInAGivenGroupOfRingMovesAndWhatItIsThatNoRingIsStuck
import Theorems.Thm_APFSib_The_results_on_held_rings_need_no_two_rings_swapped_alone_but_only_that_no_ring_is_stuck_and_at_two_rings_that_asks_for_the_swap_itself

set_option autoImplicit false

namespace APFSib.FewerMoves

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open scoped ComplexOrder

variable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))

variable {G}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

open APFSib.K2OneRun (left right rings beside)

/-- two members of one context, each asked with allowed runs only -/
noncomputable def togetherG (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (m n : ℕ) : APFTarget.Composite where
  A := fragmentG (evens m) eps heps (T m) (hT m)
  B := fragmentG (evens n) eps heps (T n) (hT n)
  AB := fragmentG (evens (m * n)) eps heps (T (m * n)) (hT (m * n))
  pairSt F G := ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩
  pairEf q q' := ⟨questionOfBoth eps heps T hT q.1 q'.1, a_question_of_both_is_allowed q.2 q'.2⟩

end APFSib.FewerMoves
