/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_EveryUpdateOffersTheSameThreeSourceReadingsToTheOtherRing
title: A fixed contact follows every ordinary source update without a supplied sampling time
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A fixed contact follows every ordinary source update without a supplied sampling time. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_original_trial_supplies_all_phase_controls_and_one_common_test_of_the_motion

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

/-- The contact sees the drive, the two ordered outputs, and the old partner drive. -/
abbrev Rule := Bool → Bool → Bool → Bool → Bool
def detect (a x y b : Bool) : Bool := b || (a != (x == y))
def readAt (f : Rule) (r : Stage) := f r.1 (r.2 3) (r.2 7)
def cycleRead (f : Rule) (p : Fin 4) (b : Bool) :=
  readAt f (sample p 3) (readAt f (sample p 2) (readAt f (sample p 1) (readAt f (sample p 0) b)))

/-- Endpoint tests from clear at each possible phase. No intermediate deadline. -/
def endpoints (f : Rule) : Prop := ∀ p : Fin 4,
    readAt f (held p) false = false ∧ cycleRead f p false = true ∧
    readAt f (held (p+1)) (cycleRead f p false) = true ∧
    cycleRead f (p+1) (cycleRead f p false) = true

def matchE : Expr := .beside (conjE (.var 6) (.var 10))
    (conjE (.cross (.var 6)) (.cross (.var 10)))
def diffE : Expr := .beside (conjE (.var 2) (.cross matchE))
    (conjE (.cross (.var 2)) matchE)

/-- none clears the partner, some false is the uncoupled control, some true keeps the first hit. -/
def driveE : Option Bool → Expr
  | none => conjE (.cross (.var 1)) (.var 11)
  | some false => .var 11
  | some true => .beside (.var 11) (conjE (.var 1) diffE)

def live (m : Option Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = 9 then driveE m else .var (2+j.val))
def contactW (m : Option Bool) : LocalWord :=
  .single (.marks (0,0) (.wire twoModulators (live m)))
def connect (m : Option Bool) (s : Room) : Room := (s.1,runWire twoModulators.dims (live m) s.2)
def flag (m : Option Bool) (r : Stage) (b : Bool) : Bool :=
  match m with
  | none => false
  | some false => b
  | some true => readAt detect r b

def clearW : LocalWord := (contactW none).append four
def cleared (s : Room) : Room := Raw286.turn (connect none s)
def beatW (a : Bool) : LocalWord :=
  ((atom false).append (contactW (some a))).append (.single (tick 1))
def beat (a : Bool) (s : Room) : Room :=
  act (tick 1) (connect (some a) (advance false s))
def pairStep (a : Bool) (r u : Stage) : Stage × Stage :=
  let x := command false r
  (x,command false (flag (some a) x u.1,u.2))

def beginW : LocalWord := .single (Split150.feedback 0)
def startTurn (s : Room) := act (Split150.feedback 0) s
def blockW (a : Bool) : Bool → LocalWord
  | false => beatW a
  | true => (((beginW.append (beatW a)).append (beatW a)).append (beatW a)).append (beatW a)
def blockEnd (a : Bool) (s : Room) : Bool → Room
  | false => beat a s
  | true => beat a (beat a (beat a (beat a (startTurn s))))
def nextPair (a : Bool) (p q : Fin 4) (c : Bool) : Pair :=
  if c then (p+1,target (input q || a) q) else (p,q)

def history (a : Bool) : List Bool → LocalWord
  | [] => .nil _
  | c::t => (blockW a c).append (history a t)
def doneAt (a : Bool) : List Bool → Room → Room
  | [],s => s
  | c::t,s => doneAt a t (blockEnd a s c)
def positions (a : Bool) : List Bool → Pair → Pair
  | [],x => x
  | c::t,x => positions a t (nextPair a x.1 x.2 c)
def occurs : List Bool → Bool
  | [] => false
  | c::t => c || occurs t

end Seeker.Raw288
