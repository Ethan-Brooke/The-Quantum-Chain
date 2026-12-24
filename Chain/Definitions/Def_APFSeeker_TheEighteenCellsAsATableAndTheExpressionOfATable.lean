/-
name: APFSeeker_TheEighteenCellsAsATableAndTheExpressionOfATable
title: The eighteen cells as a table and the expression of a table
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Data, bits, unpack, pack, tree, formula, Policy, control. Built before it is run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWireThatExchangesTheTwoRings
import Theorems.Thm_APFSeeker_One_free_wire_exchanges_the_two_rings_whole_and_where_they_agree_no_yes_or_no_that_goes_by_the_later_words_alone_can_pick_one_of_them

set_option autoImplicit false

namespace Balance365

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

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

open WireCheck (see)

abbrev Data := Fin 18 → Bool

def bits (m : Mem) : Data := fun j => value (m.2 j)

def unpack (u : Data) : St × St :=
  ((u 0,fun i => u ⟨i.val+1,by omega⟩),(u 9,fun i => u ⟨i.val+10,by omega⟩))

def pack (u : St × St) : Data :=
  ![u.1.1,u.1.2 0,u.1.2 1,u.1.2 2,u.1.2 3,u.1.2 4,u.1.2 5,u.1.2 6,u.1.2 7,
    u.2.1,u.2.2 0,u.2.2 1,u.2.2 2,u.2.2 3,u.2.2 4,u.2.2 5,u.2.2 6,u.2.2 7]

/-- Fixed syntax for a Boolean function. The recursion builds an expression
    before execution. Every leaf is a constant in the original language. -/
def tree (P : Data → Bool) : List (Fin 18) → Data → Expr
  | [],v => if P v then .cross .blank else .blank
  | j :: l,v => WireCheck.branch (.var (2+j.val)) fun b =>
      tree P l (Function.update v j b)

def formula (P : Data → Bool) := tree P (List.finRange 18) (fun _ => false)

abbrev Policy := (St × St) → St × St

/-- One fixed wire for the whole table. The wire can be very large. -/
def control (F : Policy) : Lead :=
  (idle.1, fun j => formula (fun v => pack (F (unpack v)) j))

end Balance365
