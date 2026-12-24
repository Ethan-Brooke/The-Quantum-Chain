/-
name: APFSEO_WhatIsReachedOnTheServiceByARunAndTwoRunsWithOneBeginning
title: What is reached on the service by a run and two runs with one beginning
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: realized, firstA, firstB, cycle32. And a loop of thirty two changes.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheChangesMadeOnEachOfTheTwoRings
import Definitions.Def_APFSEO_ARunOfSingleGateChangesAsARunOfWires
import Theorems.Thm_APFSEO_Where_two_rings_settle_is_fixed_by_their_starts_and_by_how_many_gate_changes_each_has_made_whatever_the_order_and_whatever_contacts_were_missed
import Theorems.Thm_APFSEO_Every_such_run_is_done_on_the_paid_service_by_free_wires_one_for_each_gate_change_and_one_for_the_contact_with_the_task_kept_at_each_cut
import Theorems.Thm_APFSEO_From_every_pair_of_settled_starts_twelve_of_the_sixteen_pairs_of_settled_ends_are_reached_with_no_contact_missed_and_the_other_four_with_one_missed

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

open ContactStudy (rings)

def realized (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room)
    (y z : St) (n : ℕ) :=
  ∃ l : List Click, valid (fire (rings s)) l = true ∧ misses l = n ∧
    let t := trial w s l
    paid C hr x t.1 t.2 ∧ rings t.2 = (y,z) ∧ charge t.1 = keys ∧
      (∀ ε, bill86 ε t.1 = 3*ε) ∧
      (answer C x t.1 ↔ z.2 3 = true) ∧
      ∀ ε, bill86 ε (t.1.append Blank362.screen) = 3*ε

def firstA : List Click :=
  [(0,0,false),(0,1,false),(0,6,false),(1,0,false),(1,1,false),(1,6,false)] ++
  [(0,7,false),(0,4,false),(0,3,false),(1,7,false),(0,2,false),(0,1,false)]

def firstB : List Click :=
  [(0,0,false),(0,1,false),(0,6,false),(1,0,false),(1,1,false),(1,6,false)] ++
  [(1,7,false),(1,4,false),(1,3,false),(0,7,false),(1,2,false),(1,1,false)]

def cycle32 : List Click :=
  [(0,4,false), (0,3,false), (1,4,false), (0,2,false), (1,3,false), 
   (0,1,false), (1,2,false), (0,4,false), (1,1,false), (0,5,false), 
   (1,4,false), (0,7,false), (1,5,false), (0,6,false), (1,7,false), 
   (0,0,false), (1,6,false), (0,2,false), (1,0,false), (0,3,false), 
   (1,2,false), (0,0,false), (1,3,false), (0,1,false), (1,0,false), 
   (0,5,false), (1,1,false), (0,6,false), (1,5,false), (0,7,false), 
   (1,6,false), (1,7,false)]

end SerialContact
