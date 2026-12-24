/-
name: APFBuilder_TheRunsALinkIsCrossedByTheTurnOntoTheNextAxisAsTwoMergedRunsAndTheQuestionAlongEachAxis
title: The runs a link is crossed by, the turn onto the next axis as two merged runs, and the question along each axis
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, three older ends derived on held rings (Closet builder/658), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: knocks, runsOfWay, runsOver, carriedBy, crossing, threeCarried, relayRuns, sideRuns, bothKnocked, axisRun, axisM, ray. With the rank one matrix of a family.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Theorems.Thm_APFSib_the_loops_are_a_group_told_apart_by_completed_scores_and_the_common_turns_they_make_come_as_near_as_wanted_to_the_whole_circle_which_single_runs_do_not
import Theorems.Thm_APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
import Theorems.Thm_APFSib_the_K5_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached
import Theorems.Thm_APFSib_the_four_ends_on_families_with_no_member_repeated_the_number_sum_one_drawing_K3_at_a_place_and_the_fields_end_so_call_24_is_not_reached
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies

set_option autoImplicit false

namespace APFBuilder.Derived658

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings

open APFPaper5.K1.SideAndRing APFOccupant.Crossings

variable {n : ℕ}

/-- `k` knocks of the one ring -/
def knocks (k : ℕ) : List (RMove 1) := List.replicate k (.knock 0)

/-- the two runs that a held way is crossed by, one for each of its outputs: the first output's sign, and the second's a knock further on -/
def runsOfWay (v : WayN 1) : Branch 1 := [knocks (if v.2.1 then 2 else 0), knocks (if v.2.2 then 3 else 1)]

/-- a link, as the list of held ways it carries, and the merged runs it is crossed by -/
def runsOver (l : List (WayN 1)) : Branch 1 := l.flatMap runsOfWay

/-- the tally of the ways a link carries -/
def carriedBy (l : List (WayN 1)) : WayN 1 → ℤ := fun v => (l.count v : ℤ)

/-- to cross the link is to multiply by the number of the ways it carries -/
def crossing (l : List (WayN 1)) : GaussianInt →+ GaussianInt := AddMonoidHom.mulLeft (numN (carriedBy l) 0)

/-- two of one way and one of another -/
def threeCarried : List (WayN 1) := [(0, false, false), (0, false, false), (0, true, false)]

open APFSib.Place

/-- the turn onto the next axis, as two merged runs: one leaves each ring in its place and knocks the second three times, the other changes the two rings over
and knocks the first once -/
def relayRuns : Branch 2 := [[.knock 1, .knock 1, .knock 1], [.knock 0, .exch (Equiv.swap 0 1)]]

/-- what keeps the part on one side, as two merged runs: do nothing, and turn the other ring right round -/
def sideRuns (s : Bool) : Branch 2 := [[], if s then [.knock 1, .knock 1] else [.knock 0, .knock 0]]

/-- the common knock of the two rings, as one run -/
def bothKnocked : Branch 2 := [[.knock 0, .knock 1]]

/-- the question along each axis, one run each: turn the second ring right round; change the two over, and knock the first once and the second three times;
change the two over -/
def axisRun : Fin 3 → List (RMove 2)
  | 0 => [.knock 1, .knock 1]
  | 1 => [.knock 0, .knock 1, .knock 1, .knock 1, .exch (Equiv.swap 0 1)]
  | 2 => [.exch (Equiv.swap 0 1)]

/-- the three as matrices -/
def axisM : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, -1]
  | 1 => !![0, Complex.I; -Complex.I, 0]
  | 2 => !![0, 1; 1, 0]

/-- the rank-one matrix of a family's number -/
noncomputable def ray (P : List (Outs n)) : Matrix (Fin n) (Fin n) ℂ := vecMulVec (famNum P) (star (famNum P))

end APFBuilder.Derived658
