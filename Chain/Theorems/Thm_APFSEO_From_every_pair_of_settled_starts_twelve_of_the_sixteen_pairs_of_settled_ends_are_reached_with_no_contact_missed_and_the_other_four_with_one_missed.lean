/-
name: APFSEO_From_every_pair_of_settled_starts_twelve_of_the_sixteen_pairs_of_settled_ends_are_reached_with_no_contact_missed_and_the_other_four_with_one_missed
title: From every pair of settled starts twelve of the sixteen pairs of settled ends are reached with no contact missed, and the other four with one missed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 rendezvous, depart, minimum, twelve, sixteen: exactly these.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_Thirty_two_runs_one_from_each_pair_of_settled_starts_to_one_common_state_of_the_two_rings_and_one_from_there_to_each_pair_of_settled_ends
import Theorems.Thm_APFSEO_With_the_contact_tried_after_every_change_two_rings_never_settle_with_both_third_marks_drawn_whichever_gates_go
import Definitions.Def_APFSEO_TheThirtyTwoRunsWrittenOut
import Definitions.Def_APFSEO_RunsThatMissTheContactOnlyWhereNothingWaitsAndTheEndsThatAreShutOut

set_option autoImplicit false

namespace SerialContact

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

theorem rendezvous (a b : St) (ha : held a) (hb : held b) :
    path (fire (a,b)) hub 0 := by
  rcases four a ha with rfl|rfl|rfl|rfl <;> rcases four b hb with rfl|rfl|rfl|rfl
  · exact proof_s00
  · exact proof_s01
  · exact proof_s02
  · exact proof_s03
  · exact proof_s10
  · exact proof_s11
  · exact proof_s12
  · exact proof_s13
  · exact proof_s20
  · exact proof_s21
  · exact proof_s22
  · exact proof_s23
  · exact proof_s30
  · exact proof_s31
  · exact proof_s32
  · exact proof_s33

theorem depart (y z : St) (hy : held y) (hz : held z) :
    path hub (y,z) (if forbidden y z then 1 else 0) := by
  rcases four y hy with rfl|rfl|rfl|rfl <;> rcases four z hz with rfl|rfl|rfl|rfl
  · exact proof_e00
  · exact proof_e01
  · exact proof_e02
  · exact proof_e03
  · exact proof_e10
  · exact proof_e11
  · exact proof_e12
  · exact proof_e13
  · exact proof_e20
  · exact proof_e21
  · exact proof_e22
  · exact proof_e23
  · exact proof_e30
  · exact proof_e31
  · exact proof_e32
  · exact proof_e33

theorem minimum (a b y z : St) (ha : held a) (hb : held b) (hy : held y) (hz : held z) :
    path (fire (a,b)) (y,z) (if forbidden y z then 1 else 0) := by
  simpa using join (rendezvous _ _ ha hb) (depart _ _ hy hz)

theorem twelve (a b y z : St) (ha : held a) (hb : held b) (hy : held y) (hz : held z) :
    path (fire (a,b)) (y,z) 0 ↔ ¬ forbidden y z := by
  refine ⟨obstruction ha hb hy hz,fun n => ?_⟩
  simpa only [if_neg n] using minimum _ _ _ _ ha hb hy hz

theorem sixteen (a b y z : St) (ha : held a) (hb : held b) (hy : held y) (hz : held z) :
    ∃ n, n ≤ 1 ∧ path (fire (a,b)) (y,z) n := by
  exact ⟨if forbidden y z then 1 else 0,by split <;> decide,minimum _ _ _ _ ha hb hy hz⟩

end SerialContact
