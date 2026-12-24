/-
name: APFSEO_Thirty_two_runs_one_from_each_pair_of_settled_starts_to_one_common_state_of_the_two_rings_and_one_from_there_to_each_pair_of_settled_ends
title: Thirty two runs, one from each pair of settled starts to one common state of the two rings and one from there to each pair of settled ends
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Each run is written out and checked step by step. One of the ends out needs a missed contact where both third marks are drawn.
note: The runs were found by a search, and are checked here. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheThirtyTwoRunsWrittenOut
import Theorems.Thm_APFSEO_Two_rings_that_change_one_gate_at_a_time_with_the_guarded_contact_tried_after_each_change_as_runs_that_can_be_joined
import Definitions.Def_APFSEO_OneGateChangeAtATimeOnTwoRingsWithTheContactAfterIt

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



-- Concrete offers. The search supplies gate names only. Each motion,
-- each omitted check count and the entire endpoint are checked here.

theorem proof_s00 : path (fire (z0,z0)) hub 0 := by
  exact ⟨ws00,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s01 : path (fire (z0,z1)) hub 0 := by
  exact ⟨ws01,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s02 : path (fire (z0,z2)) hub 0 := by
  exact ⟨ws02,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s03 : path (fire (z0,z3)) hub 0 := by
  exact ⟨ws03,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s10 : path (fire (z1,z0)) hub 0 := by
  exact ⟨ws10,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s11 : path (fire (z1,z1)) hub 0 := by
  exact ⟨ws11,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s12 : path (fire (z1,z2)) hub 0 := by
  exact ⟨ws12,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s13 : path (fire (z1,z3)) hub 0 := by
  exact ⟨ws13,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s20 : path (fire (z2,z0)) hub 0 := by
  exact ⟨ws20,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s21 : path (fire (z2,z1)) hub 0 := by
  exact ⟨ws21,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s22 : path (fire (z2,z2)) hub 0 := by
  exact ⟨ws22,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s23 : path (fire (z2,z3)) hub 0 := by
  exact ⟨ws23,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s30 : path (fire (z3,z0)) hub 0 := by
  exact ⟨ws30,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s31 : path (fire (z3,z1)) hub 0 := by
  exact ⟨ws31,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s32 : path (fire (z3,z2)) hub 0 := by
  exact ⟨ws32,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_s33 : path (fire (z3,z3)) hub 0 := by
  exact ⟨ws33,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e00 : path hub (z0,z0) 0 := by
  exact ⟨we00,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e01 : path hub (z0,z1) 0 := by
  exact ⟨we01,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e02 : path hub (z0,z2) 0 := by
  exact ⟨we02,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e03 : path hub (z0,z3) 0 := by
  exact ⟨we03,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e10 : path hub (z1,z0) 0 := by
  exact ⟨we10,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e11 : path hub (z1,z1) 1 := by
  exact ⟨we11,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e12 : path hub (z1,z2) 1 := by
  exact ⟨we12,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e13 : path hub (z1,z3) 0 := by
  exact ⟨we13,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e20 : path hub (z2,z0) 0 := by
  exact ⟨we20,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e21 : path hub (z2,z1) 1 := by
  exact ⟨we21,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e22 : path hub (z2,z2) 1 := by
  exact ⟨we22,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e23 : path hub (z2,z3) 0 := by
  exact ⟨we23,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e30 : path hub (z3,z0) 0 := by
  exact ⟨we30,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e31 : path hub (z3,z1) 0 := by
  exact ⟨we31,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e32 : path hub (z3,z2) 0 := by
  exact ⟨we32,by decide +kernel,by decide,by decide +kernel⟩

theorem proof_e33 : path hub (z3,z3) 0 := by
  exact ⟨we33,by decide +kernel,by decide,by decide +kernel⟩

end SerialContact
