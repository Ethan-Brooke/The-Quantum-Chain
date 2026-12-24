/-
name: APFSeeker_ThePhasesOfTheFirstMarksOfTwoMembersAndTheWordThatHoldsTwoRingsThere
title: The phases of the first marks of two members and the word that holds two rings there
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: phaseOf, first, seedAt, seed, started, start. From the original source.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_WhatCanFollowAWordOfTheOriginalServiceAtABudget
import Theorems.Thm_APFSeeker_On_the_original_service_a_finished_wire_that_leaves_the_listed_marks_on_keeps_the_whole_task_and_what_can_follow_is_then_told_by_the_listed_and_the_inner_marks_alone

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open Seeker.Interface149 (input eight)

open Seeker.Frame194 (paired)

open PortGate093 (literal)

open Seeker.Trial150 (Complete)

/-- Four signs of each incoming ring in output order (3,7). -/
def phaseOf (f : Bool → Bool) : Fin 4 :=
  if f false then (if f true then 1 else 0) else (if f true then 2 else 3)

def first (p : Data) (b : Bool) : Fin 4 :=
  phaseOf fun j => if b then p.2 (0,j) else p.1 (0,j)

def seedAt (v : Bool → Fin 4) : Lead :=
  (fun _ => .cross .blank,fun j =>
    let a := v (decide (9 ≤ j.val))
    if j.val % 9 = 0 then literal (input a)
    else literal (eight a ⟨(j.val % 9)-1,by omega⟩))

def seed (p : Data) := seedAt (first p)

def started (p : Data) := acted (seed p) kept

def start (p : Data) := Seeker.Coupling.trial.append (applyWire (seed p))

end Seeker.Delivery376
