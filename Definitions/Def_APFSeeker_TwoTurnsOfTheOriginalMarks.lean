/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_TwoTurnsOfTheOriginalMarks
title: Two native ways to turn the held signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: One wire exchanges four pairs of gates. The other redraws the gates from the two crossed signs. The distinction functions are the actual outputs.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_settling_again_and_keeping_the_old_answer_are_separate_on_the_original_trial
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords

set_option autoImplicit false

namespace Seeker.Reentry303
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

variable {C : NNReal} {n : Fin 4}

/-- Both operations use only the gates inside the first place. -/
def exchangeFour : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    match j.val with
    | 1 => .var 7
    | 2 => .var 8
    | 3 => .var 6
    | 4 => .var 5
    | 5 => .var 3
    | 6 => .var 4
    | 7 => .var 10
    | 8 => .var 9
    | _ => .var (2 + j.val))

/-- Variables 6 and 10 are gates 3 and 7 of the original first ring. -/
def fromSigns : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    match j.val with
    | 1 => .cross (.beside (.var 6) (.cross (.var 10)))
    | 2 => .cross (.beside (.var 6) (.var 10))
    | 3 => .var 6
    | 4 => .cross (.var 6)
    | 5 => .cross (.beside (.cross (.var 6)) (.var 10))
    | 6 => .cross (.beside (.cross (.var 6)) (.cross (.var 10)))
    | 7 => .var 10
    | 8 => .cross (.var 10)
    | _ => .var (2 + j.val))

def wiring (d : Bool) := if d then fromSigns else exchangeFour

def frag (d : Bool) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (wiring d))

def once (d : Bool) : LocalWord := .single (frag d)

def advance (d : Bool) (x : Room) : Room := act (frag d) x

def times (d : Bool) : Nat → LocalWord
  | 0 => .nil _
  | k+1 => (times d k).append (once d)

def signsAt (j : Bool) (x : Room) : Bool := (context89 x.2 0).2 (if j then 7 else 3)

def turnGates (g : Gates) : Gates :=
  let p := g 3
  let q := g 7
  ![!(p || !q), !(p || q), p, !p, !(!p || q), !(!p || !q), q, !q]

def permuteGates (g : Gates) : Gates := ![g 4,g 5,g 3,g 2,g 0,g 1,g 7,g 6]

def image (d : Bool) (x : Reading) : Reading :=
  (x.1, if d then turnGates x.2 else permuteGates x.2)

end Seeker.Reentry303
