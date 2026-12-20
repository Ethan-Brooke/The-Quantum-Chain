/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_TheTwoPartnerGatesCanFeedTheirDrawnPlaceBackIntoItsOwnSign
title: One fixed wire feeds the two partner gates into their own drawn place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: One fixed wire feeds the two partner gates into their own drawn place. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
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

/-- After a tick, keep the old sign or raise it from gate 1 or its twin gate 5
when the place's own cell is drawn. Positions 4 and 8 are raw variables. -/
def echoExpr : Expr :=
  .beside (.var 2) (.cross (.beside (.cross (.var 0))
    (.cross (.beside (.var 4) (.var 8)))))

def echoWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = 0 then echoExpr else .var (2+j.val))

def echo : LocalWord := .single (.marks (0,0) (.wire twoModulators echoWire))

def feed (s : Room) : Room := (s.1,runWire twoModulators.dims echoWire s.2)

def level (x : Stage) : Stage := (x.1 || (x.2 1 || x.2 5),x.2)

def series : ℕ → LocalWord
  | 0 => .nil _
  | n+1 => ((atom false).append echo).append (series n)

def receiving : ℕ → Room → Room
  | 0,s => s
  | n+1,s => receiving n (feed (advance false s))

def respond : ℕ → Stage → Stage
  | 0,x => x
  | n+1,x => respond n (level (command false x))

def checkFive : LocalWord := readCell (.inr (Timed150.j 0 5))

def earlyPrefix (w : LocalWord) := (w.append (program withdraw)).append readSecond
def latePrefix (w : LocalWord) := w.append (nativeWord 0)

end Seeker.Raw285
