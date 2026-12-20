/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_RelativeSignTurnsAndGateUpdatesWithoutChangingTheOrderOfTheTwoOutputs
title: The fixed output order and the two operations of a relative schedule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The fixed output order and the two operations of a relative schedule. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_original_orders_lose_the_old_answer_on_one_common_step_with_no_new_charge

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

abbrev Stage := Bool × (Fin 8 → Bool)

def held (p : Fin 4) : Stage := (input p,eight p)

def mate : Fin 8 → Fin 8 := ![4,5,3,2,0,1,7,6]

def twin (r : Stage) : Stage := (r.1,fun i => r.2 (mate i))

def command (c : Bool) (r : Stage) : Stage :=
  if c then (!r.1,r.2) else (r.1,eightStep r.1 r.2)

def play : List Bool → Stage → Stage
  | [],r => r
  | c::v,r => play v (command c r)

/-- On a drawn owner, turn the feedback. On a blank owner, pass its value through. -/
def signExpr : Expr :=
  .cross (.beside (.cross (.beside (.var 0) (.var 2)))
    (.cross (.beside (.cross (.var 0)) (.cross (.var 2)))))

def signWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = 0 then signExpr else .var (2+j.val))

def atom (c : Bool) : LocalWord :=
  if c then .single (.marks (0,0) (.wire twoModulators signWire)) else .single (tick 0)

def advance (c : Bool) (s : Room) : Room :=
  if c then (s.1,runWire twoModulators.dims signWire s.2) else act (tick 0) s

def program : List Bool → LocalWord
  | [] => .nil _
  | c::v => (atom c).append (program v)

def finish : List Bool → Room → Room
  | [],s => s
  | c::v,s => finish v (advance c s)

def motion (rev : Bool) (d p : Fin 4) := if rev then d-p else d+p

def pulses : Bool → List Bool → List Bool
  | _,[] => []
  | d,a::v => if d == a then false :: pulses a v else true :: false :: pulses a v

def interrupt := pulses false Reflection193.flipLevels

def both : LocalWord := (nativeWord 0).append (nativeWord 1)

def next (s : Room) := after 1 (after 0 s)

end Seeker.Orient283
