/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_RecoveringTheRawInputsOfEachOrdinaryRingCommand
title: Following the actual nested forms backward through a known schedule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Following the actual nested forms backward through a known schedule. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_gate_one_answer_can_be_read_and_then_lost_inside_the_very_same_paid_history

set_option autoImplicit false

namespace Seeker.Raw285

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284

/-- Both functions examine syntax. Neither is a native fragment. -/
def branchL : Form → Form
  | .cross (.beside a _) => a
  | _ => .blank

def branchR : Form → Form
  | .cross (.beside _ b) => b
  | _ => .blank

def beforeCell (b : Bool) (m : Fin 18 → Form) (j : Fin 18) : Form :=
  if b then
    if j.val = 0 then branchR (branchL (m 0)) else m j
  else
    match j.val with
    | 1 => branchL (m 2)
    | 2 => branchL (m 7)
    | 3 => branchR (m 2)
    | 4 => branchR (m 3)
    | 5 => branchR (m 4)
    | 6 => branchR (m 8)
    | 7 => branchR (m 5)
    | 8 => branchR (m 1)
    | _ => m j

def unwrap (b : Bool) (s : Room) : Room :=
  (s.1, s.2.1, beforeCell b s.2.2)

def rewind : List Bool → Room → Room
  | [],s => s
  | b::v,s => unwrap b (rewind v s)

def oldAnswer (v : List Bool) (s : Room) : Bool :=
  (context89 (rewind v s).2 0).2 1

end Seeker.Raw285
