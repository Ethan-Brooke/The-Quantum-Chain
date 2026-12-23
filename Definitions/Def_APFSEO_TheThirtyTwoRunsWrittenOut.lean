/-
name: APFSEO_TheThirtyTwoRunsWrittenOut
title: The thirty two runs written out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: ws00, ws01, ws02, ws03, ws10, ws11, ws12, ws13, ws20, ws21, ws22, ws23, ws30, ws31, ws32, ws33, we00, we01, we02, we03, we10, we11, we12, we13, we20, we21, we22, we23, we30, we31, we32, we33. By ring and gate.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneGateChangeAtATimeOnTwoRingsWithTheContactAfterIt
import Theorems.Thm_APFSEO_Two_rings_that_change_one_gate_at_a_time_with_the_guarded_contact_tried_after_each_change_as_runs_that_can_be_joined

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

def ws00 : List Click :=
  [(0,0,false),(0,2,false),(0,3,false),(0,0,false),(0,1,false),(0,5,false),
   (0,6,false),(0,7,false),(1,0,false),(1,2,false),(1,3,false),(1,0,false),
   (1,1,false),(1,5,false),(1,6,false),(1,7,false)]

def ws01 : List Click :=
  [(0,0,false),(0,2,false),(0,3,false),(0,0,false),(0,1,false),(0,5,false),
   (0,6,false),(0,7,false),(1,0,false),(1,1,false),(1,6,false),(1,7,false)]

def ws02 : List Click :=
  [(0,0,false),(0,2,false),(0,3,false),(0,0,false),(0,1,false),(0,5,false),
   (0,6,false),(0,7,false)]

def ws03 : List Click :=
  [(0,0,false),(0,2,false),(0,3,false),(0,0,false),(0,1,false),(0,5,false),
   (0,6,false),(0,7,false),(1,4,false),(1,5,false),(1,7,false),(1,6,false),
   (1,0,false),(1,2,false),(1,3,false),(1,0,false),(1,1,false),(1,5,false),
   (1,6,false),(1,7,false)]

def ws10 : List Click :=
  [(0,0,false),(0,1,false),(0,6,false),(0,7,false),(1,0,false),(1,2,false),
   (1,3,false),(1,0,false),(1,1,false),(1,5,false),(1,6,false),(1,7,false)]

def ws11 : List Click :=
  [(0,0,false),(0,1,false),(0,6,false),(0,7,false),(1,0,false),(1,1,false),
   (1,6,false),(1,7,false)]

def ws12 : List Click :=
  [(0,0,false),(0,1,false),(0,6,false),(0,7,false)]

def ws13 : List Click :=
  [(0,0,false),(0,1,false),(0,6,false),(0,7,false),(1,4,false),(1,5,false),
   (1,7,false),(1,6,false),(1,0,false),(1,2,false),(1,3,false),(1,0,false),
   (1,1,false),(1,5,false),(1,6,false),(1,7,false)]

def ws20 : List Click :=
  [(1,0,false),(1,2,false),(1,3,false),(1,0,false),(1,1,false),(1,5,false),
   (1,6,false),(1,7,false)]

def ws21 : List Click :=
  [(1,0,false),(1,1,false),(1,6,false),(1,7,false)]

def ws22 : List Click :=
  []

def ws23 : List Click :=
  [(1,4,false),(1,5,false),(1,7,false),(1,6,false),(1,0,false),(1,2,false),
   (1,3,false),(1,0,false),(1,1,false),(1,5,false),(1,6,false),(1,7,false)]

def ws30 : List Click :=
  [(0,4,false),(0,5,false),(0,7,false),(0,6,false),(0,0,false),(0,2,false),
   (0,3,false),(0,0,false),(0,1,false),(0,5,false),(0,6,false),(0,7,false),
   (1,0,false),(1,2,false),(1,3,false),(1,0,false),(1,1,false),(1,5,false),
   (1,6,false),(1,7,false)]

def ws31 : List Click :=
  [(0,4,false),(0,5,false),(0,7,false),(0,6,false),(0,0,false),(0,2,false),
   (0,3,false),(0,0,false),(0,1,false),(0,5,false),(0,6,false),(0,7,false),
   (1,0,false),(1,1,false),(1,6,false),(1,7,false)]

def ws32 : List Click :=
  [(0,4,false),(0,5,false),(0,7,false),(0,6,false),(0,0,false),(0,2,false),
   (0,3,false),(0,0,false),(0,1,false),(0,5,false),(0,6,false),(0,7,false)]

def ws33 : List Click :=
  [(0,4,false),(0,5,false),(0,7,false),(0,6,false),(0,0,false),(0,2,false),
   (0,3,false),(0,0,false),(0,1,false),(0,5,false),(0,6,false),(0,7,false),
   (1,4,false),(1,5,false),(1,7,false),(1,6,false),(1,0,false),(1,2,false),
   (1,3,false),(1,0,false),(1,1,false),(1,5,false),(1,6,false),(1,7,false)]

def we00 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (1,4,false),(1,3,false),(1,2,false),(0,7,false),(1,1,false),(1,4,false),
   (1,5,false),(1,7,false),(0,6,false),(1,6,false)]

def we01 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (1,4,false),(1,3,false),(1,2,false),(1,1,false),(1,4,false),(1,5,false),
   (1,7,false),(1,6,false),(0,7,false),(1,0,false),(1,2,false),(1,3,false),
   (0,6,false),(1,5,false)]

def we02 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (1,4,false),(1,3,false),(1,2,false),(1,1,false),(1,4,false),(1,5,false),
   (1,7,false),(1,6,false),(1,0,false),(1,2,false),(1,3,false),(0,7,false),
   (1,0,false),(1,1,false),(1,5,false),(1,6,false),(1,7,false),(0,6,false)]

def we03 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(1,4,false),(1,3,false),(0,6,false),(1,2,false),(1,1,false)]

def we10 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(1,4,false),(1,3,false),
   (1,2,false),(1,1,false),(1,4,false),(1,5,false),(1,7,false),(0,3,false),
   (0,5,false),(1,6,false)]

def we11 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(1,4,false),(1,3,false),
   (1,2,false),(1,1,false),(1,4,false),(1,5,false),(1,7,false),(1,6,false),
   (1,0,false),(1,2,false),(0,3,true),(1,3,false),(0,5,false),(1,5,false)]

def we12 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(1,4,false),(1,3,false),
   (1,2,false),(1,1,false),(1,4,false),(1,5,false),(1,7,false),(1,6,false),
   (1,0,false),(1,2,false),(1,3,false),(1,0,false),(1,1,false),(1,5,false),
   (1,6,false),(0,3,true),(1,7,false),(0,5,false)]

def we13 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(1,4,false),(1,3,false),
   (0,3,false),(0,5,false),(1,2,false),(1,1,false)]

def we20 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(0,3,false),(0,0,false),
   (0,1,false),(0,5,false),(0,6,false),(1,4,false),(1,3,false),(1,2,false),
   (1,1,false),(1,4,false),(1,5,false),(1,7,false),(0,7,false),(1,6,false)]

def we21 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(0,3,false),(0,0,false),
   (0,1,false),(0,5,false),(0,6,false),(1,4,false),(1,3,false),(1,2,false),
   (1,1,false),(1,4,false),(1,5,false),(1,7,false),(1,6,false),(1,0,false),
   (1,2,false),(0,7,true),(1,3,false),(1,5,false)]

def we22 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(0,3,false),(0,0,false),
   (0,1,false),(0,5,false),(0,6,false),(1,4,false),(1,3,false),(1,2,false),
   (1,1,false),(1,4,false),(1,5,false),(1,7,false),(1,6,false),(1,0,false),
   (1,2,false),(1,3,false),(1,0,false),(1,1,false),(1,5,false),(1,6,false),
   (0,7,true),(1,7,false)]

def we23 : List Click :=
  [(0,4,false),(0,3,false),(0,2,false),(0,1,false),(0,4,false),(0,5,false),
   (0,7,false),(0,6,false),(0,0,false),(0,2,false),(0,3,false),(0,0,false),
   (0,1,false),(0,5,false),(0,6,false),(1,4,false),(1,3,false),(0,7,false),
   (1,2,false),(1,1,false)]

def we30 : List Click :=
  [(0,4,false),(1,4,false),(1,3,false),(1,2,false),(0,3,false),(1,1,false),
   (1,4,false),(1,5,false),(1,7,false),(0,2,false),(0,1,false),(1,6,false)]

def we31 : List Click :=
  [(0,4,false),(1,4,false),(1,3,false),(1,2,false),(1,1,false),(1,4,false),
   (1,5,false),(1,7,false),(1,6,false),(0,3,false),(1,0,false),(1,2,false),
   (1,3,false),(0,2,false),(0,1,false),(1,5,false)]

def we32 : List Click :=
  [(0,4,false),(1,4,false),(1,3,false),(1,2,false),(1,1,false),(1,4,false),
   (1,5,false),(1,7,false),(1,6,false),(1,0,false),(1,2,false),(1,3,false),
   (0,3,false),(1,0,false),(1,1,false),(1,5,false),(1,6,false),(1,7,false),
   (0,2,false),(0,1,false)]

def we33 : List Click :=
  [(0,4,false),(0,3,false),(1,4,false),(1,3,false),(0,2,false),(0,1,false),
   (1,2,false),(1,1,false)]

end SerialContact
