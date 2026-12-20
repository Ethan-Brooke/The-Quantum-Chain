/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_APaidStageAndASecondRingThatCanRememberAnUnfinishedKnock
title: Compare native completion with a conditional turn of the second ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Compare native completion with a conditional turn of the second ring. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_can_settle_and_forget_or_keep_the_first_answer_at_the_same_complete_price

set_option autoImplicit false

namespace Seeker.Raw286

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

def atCut (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (s : Room)
    (r q : Stage) : Prop :=
  Complete C hr b w s ∧ (∀ i, value (s.2.1 i) = true) ∧
    context89 s.2 0 = r ∧ context89 s.2 1 = q

def opening : LocalWord := .cons (Split150.feedback 0) (.single (tick 0))
def begun (s : Room) := act (tick 0) (act (Split150.feedback 0) s)
def rest (s : Room) := finish waitThree s

/-- The first sign is low and either half of the paired response is still drawn. -/
def pulse (r : Stage) : Bool := !r.1 && (r.2 1 || r.2 5)

def load (r q : Stage) : Stage := if pulse r then command true q else q

def testExpr : Expr :=
  .cross (.beside (.cross (.var 1)) (.beside (.var 2) (.cross (.beside (.var 4) (.var 8)))))

/-- XOR this test with the second sign. The second own cell guards the change. -/
def transferExpr : Expr :=
  .cross (.beside (.cross (.beside testExpr (.var 11)))
    (.cross (.beside (.cross testExpr) (.cross (.var 11)))))

def contactWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = 9 then transferExpr else .var (2+j.val))

def contact : LocalWord := .single (.marks (0,0) (.wire twoModulators contactWire))
def touch (s : Room) : Room := (s.1,runWire twoModulators.dims contactWire s.2)

def four : LocalWord :=
  .cons (tick 1) (.cons (tick 1) (.cons (tick 1) (.single (tick 1))))

def turn (s : Room) : Room :=
  act (tick 1) (act (tick 1) (act (tick 1) (act (tick 1) s)))

def finishOther (q : Stage) :=
  command false (command false (command false (command false q)))

def remember := (contact.append (program waitThree)).append four
def saved (s : Room) := turn (rest (touch s))
def witnessRead := readCell (.inr (Timed150.j 1 2))
def earlier (w : LocalWord) := w.append opening
def later (w : LocalWord) := w.append (nativeWord 0)

end Seeker.Raw286
