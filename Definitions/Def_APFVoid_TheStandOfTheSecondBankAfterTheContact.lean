/-
name: APFVoid_TheStandOfTheSecondBankAfterTheContact
title: The stand of the second bank after the contact
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: eqb, other, phase, stepPair, pos, displayed. And a run of advances of the two.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone

set_option autoImplicit false

noncomputable section

namespace Astra.SharedGate096

open APFPaper1.Continuation APFOne LawsOfForm

open Seeker.Dispatch (Room keys)

open OccupiedFlight (charge)

open TwoInputs096 (Phase Pair lamp ready joined answer twoHeld)

open Seeker.Keep233 (code panel)

open Seeker.Interface149 (input eight)

open Seeker.Prepare150 (atPhase)

open Seeker.Knock132 (nativeWord after)

open Seeker.Domain089 (context89)

def eqb (a b : Bool) := (!(a || b) || !(!a || !b))

def other (p : Pair) : Bool :=
  let a := eight p.1 3
  let b := eight p.1 7
  if eqb a b then !(eqb a (eight p.2 7)) else eqb a (eight p.2 3)

def phase (p : Pair) : Phase := p.1+p.2+1

/-- A direct history uses the named original knock on each separate input.
    The marking actually stored by 233 after every prefix can be compared
    with a single ring running forward once per event. -/
def stepPair (b : Bool) (p : Pair) : Pair :=
  if b then (p.1+1,p.2) else (p.1,p.2+1)

def pos (p : Pair) : List Bool → Pair
  | [] => p
  | i::is => stepPair i (pos p is)

def displayed (s : Room) (p : Pair) (h : List Bool) :=
  Seeker.Prepare150.reached 1 h.length (joined s p)

end Astra.SharedGate096
