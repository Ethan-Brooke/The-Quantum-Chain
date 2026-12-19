/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_TheLiveSignAndFourGatesOfAnUnfinishedTurn
title: One fixed wire takes its signal from the sign and four source gates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: One fixed wire takes its signal from the sign and four source gates. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_can_pass_the_first_answer_to_the_partner_or_complete_without_saving_it

set_option autoImplicit false

namespace Seeker.Raw287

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
open Seeker.Response284 Seeker.Raw286

def shown (x : Stage) := (x.2 3,x.2 7)
def lag (x : Stage) : Bool := x.1 != (x.2 3 == x.2 7)

def busy (x : Stage) : Bool :=
  (x.1 && !((x.2 1 && x.2 7) || (x.2 5 && x.2 6))) ||
  (!x.1 && (x.2 1 || x.2 5))

def waits (k : Fin 4) : List Bool := List.replicate k.val false
def sample (p k : Fin 4) := play (waits k) (play withdraw (held p))
def path (w : LocalWord) (k : Fin 4) := (earlier w).append (program (waits k))
def place (s : Room) (k : Fin 4) := finish (waits k) (begun s)

def conjE (x y : Expr) : Expr := .cross (.beside (.cross x) (.cross y))
def signal : Expr :=
  .beside (conjE (.var 2)
    (.cross (.beside (conjE (.var 4) (.var 10)) (conjE (.var 8) (.var 9)))))
    (conjE (.cross (.var 2)) (.beside (.var 4) (.var 8)))

def switchE : Expr :=
  .beside (conjE (.var 1) signal) (conjE (.cross (.var 1)) (.var 11))

def liveWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = 9 then switchE else .var (2+j.val))

def send : LocalWord := .single (.marks (0,0) (.wire twoModulators liveWire))
def written (s : Room) : Room := (s.1,runWire twoModulators.dims liveWire s.2)
def observe := (send.append (program waitThree)).append four
def result (s : Room) := Raw286.turn (rest (written s))
def positive : LocalWord := readCell (.inr 9)
def target (a : Bool) (q : Fin 4) := if input q = a then q else q+1

def selected (u : Fin 9 → Bool) (x y : Stage) : Prop :=
  (u 0 = true → x.1 = y.1) ∧ ∀ j : Fin 8, u j.succ = true → x.2 j = y.2 j

def separates (u : Fin 9 → Bool) : Prop :=
  ∀ p q k : Fin 4, k ≠ 3 → ¬selected u (sample p k) (held q)

end Seeker.Raw287
