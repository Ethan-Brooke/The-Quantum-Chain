/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_TwoLocalSideSettingsAndTheFourOrdinaryUpdatesOfEachRing
title: A side setting from the listed cell and its own feedback followed by four E4 updates per ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: A side setting from the listed cell and its own feedback followed by four E4 updates per ring. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_fixed_run_of_ring_moves_preserves_the_earlier_paid_answer_and_never_settles_both_orders_to_the_reference
import Definitions.Def_APFSib_ADrawingCarriedByAMapOfMarksAndTheOccupantsOwnStepSetTheSideAndLetTheRingSettleOnARingAContextAndItsWays

set_option autoImplicit false

namespace Seeker.Setting282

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

abbrev Setting := Fin 2 → Bool

def low : Setting := fun _ => false

def setExpr (up : Bool) (i j : ℕ) : Expr :=
  if up then .beside (.var i) (.var j)
  else .cross (.beside (.var i) (.cross (.var j)))

/-- Copy the listed cells and all sixteen gates. The two feedback expressions
    use disjoint local inputs. Off the drawn sector a blank owner passes
    the former Boolean feedback value through. -/
def mask (a : Setting) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 0 then setExpr (a 0) 0 2
    else if j.val = 9 then setExpr (a 1) 1 11
    else .var (2+j.val))

def setWord (a : Setting) : LocalWord :=
  .single (.marks (0,0) (.wire twoModulators (mask a)))

def setRoom (a : Setting) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims (mask a) s.2)

def burst (k : Fin 2) : ℕ → LocalWord
  | 0 => .nil _
  | n+1 => (burst k n).append (.single (tick k))

def settleRoom (k : Fin 2) (s : Room) : Room := (act (tick k))^[4] s

def word (a : Setting) : LocalWord :=
  ((setWord a).append (burst 0 4)).append (burst 1 4)

def endRoom (a : Setting) (s : Room) : Room :=
  settleRoom 1 (settleRoom 0 (setRoom a s))

def onRing (a : Bool) (p : Fin 4) : Fin 4 := if a = input p then p else p+1

def onPair (a : Setting) (p : Pair) : Pair :=
  (onRing (a 0) p.1,onRing (a 1) p.2)

end Seeker.Setting282
