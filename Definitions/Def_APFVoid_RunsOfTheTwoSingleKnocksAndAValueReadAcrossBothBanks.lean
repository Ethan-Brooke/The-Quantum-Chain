/-
name: APFVoid_RunsOfTheTwoSingleKnocksAndAValueReadAcrossBothBanks
title: Runs of the two single knocks and a value read across both banks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: route, state, push, shift, Start, joint, Advances, leg. The newest knock first.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign
import Theorems.Thm_APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike

set_option autoImplicit false

noncomputable section

namespace Astra.Between096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Knock132 (nativeWord after)

open Seeker.Prepare150 (advance)

open TwoInputs096 (Pair Phase)

open EmissionMultiplicity (source W)

open Banks096 (held)

open ReadTurn096 (read askFor fromHeld)

open NativeGuard096 (law fee)

/-- The routes are listed most recent event first. -/
def route (w : W) : List (Fin 2) → W
  | [] => w
  | i::is => (route w is).append (nativeWord i)

def state (s : Room) : List (Fin 2) → Room
  | [] => s
  | i::is => after i (state s is)

def push (i : Fin 2) (p : Pair) : Pair :=
  if i=0 then (p.1+1,p.2) else (p.1,p.2+1)

def shift (p : Pair) : List (Fin 2) → Pair
  | [] => p
  | i::is => push i (shift p is)

variable {w : W} {s : Room} {p : Pair}

def Start (w : W) (s : Room) (p : Pair) :=
  Executes step w source s ∧ charge w=keys ∧ held s p

/-- A joint phase computed from the two live banks. There is no new contact
    between knocks. A phase comparison can be implemented at the end. -/
def joint (s : Room) : Phase := SharedGate096.phase (read s)

def Advances (s : Room) (J : Room → Phase) : Prop :=
  ∀ l i, J (after i (state s l))=J (state s l)+1

def leg (i : Phase) : List (Fin 2) :=
  if i=0 then [1,1,1,1] else if i=1 then [0,1,1,1] else if i=2 then [0,0,1,1] else [0,0,0,1]

end Astra.Between096
