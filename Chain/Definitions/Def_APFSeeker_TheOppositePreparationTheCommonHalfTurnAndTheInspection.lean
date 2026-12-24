/-
name: APFSeeker_TheOppositePreparationTheCommonHalfTurnAndTheInspection
title: The opposite preparation the common half turn and the inspection
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: other, otherW, halfRef, common, commonW, probeOrder, inspection, seenAt, seenW. The inspection starts with the four events that both orders share.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoOrdersAsFreeWiresOnTheSecondRing
import Theorems.Thm_APFSeeker_Both_orders_run_on_the_paid_service_with_the_task_kept_at_each_cut_one_undoes_the_other_in_every_later_word_and_one_question_at_the_whole_bill_tells_them_apart

set_option autoImplicit false

namespace Order363

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- Two forward returns physically prepare the opposite data ring. -/
def other (s : Room) := result (result s false) false

def otherW (w : Local) := extend (extend w false) false

def halfRef := [true,false,false,false,false,true,false,false,false,false].map (wire 0)

def common (s : Room) := actW (other s) halfRef

def commonW (w : Local) := (otherW w).append (appendW halfRef)

/-- The very same initial feedback, two full updates and second feedback
    as BOTH 363 programs, followed by the first fixed 362 inspection order. -/
def probeOrder : List ℕ := [0,255,255,0,103,103,111,255,255,255,223]

def inspection := probeOrder.map instr

def seenAt (s : Room) := actW s inspection

def seenW (w : Local) := w.append (appendW inspection)

end Order363
