/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_RunsOfTheTwoRingsOnTheOriginalClockAndTheTestForABlankFeedbackCell
title: Original words of two rings in the installed order and a test on the feedback cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Original words of two rings in the installed order and a test on the feedback cells. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_sign_is_inside_the_two_raw_feedback_forms_but_no_paid_reading_can_give_it

set_option autoImplicit false

namespace Seeker.Own281

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

abbrev Move := RMove 2

def letter : Move → LocalWord
  | .knock k => nativeWord k
  | .exch σ => if σ 0 = 0 then .nil _ else exchangeWord

def stepRoom : Move → Room → Room
  | .knock k, s => after k s
  | .exch σ, s => if σ 0 = 0 then s else exchangeRoom s

def phases : Move → Pair → Pair
  | .knock k, a => if k = 0 then (a.1+1,a.2) else (a.1,a.2+1)
  | .exch σ, a => if σ 0 = 0 then a else (a.2,a.1)

/-- The installed RMove list acts with the head last. -/
def spell : List Move → LocalWord
  | [] => .nil _
  | m :: w => (spell w).append (letter m)

def run : List Move → Room → Room
  | [], s => s
  | m :: w, s => stepRoom m (run w s)

def turns : List Move → Pair → Pair
  | [], a => a
  | m :: w, a => phases m (turns w a)

def rotate (e : Bool) (d a : Pair) : Pair :=
  if e then (a.2+d.1,a.1+d.2) else (a.1+d.1,a.2+d.2)

def repeatWord (w : LocalWord) : ℕ → LocalWord
  | 0 => .nil _
  | n+1 => (repeatWord w n).append w

abbrev Port := Fin 18

open Classical in
noncomputable def pin (j : Port) : Memory :=
  (fun _ => .blank,fun k : Port => if k = j then .cross .blank else .blank)

/-- Across three executions, a blank on the first and a drawn value on the
    second identify a literal copy of a chosen input in the third. -/
def tracks (v a b c : Form) : Prop := a = .blank → value b = true → c = v

def traceMem (v : Form) (a b c : Memory) : Prop :=
  (∀ i, tracks v (a.1 i) (b.1 i) (c.1 i)) ∧
  (∀ j, tracks v (a.2 j) (b.2 j) (c.2 j))

def Watch (i : Fin 2) (v : Form) (g : MCtx) (a b c : APFMark.Words.St g) : Prop :=
  ∃ e : g = twoModulators,
    traceMem v (cast (congrArg APFMark.Words.St e) a) (cast (congrArg APFMark.Words.St e) b)
      (cast (congrArg APFMark.Words.St e) c) ∧
    Raw280.side i (cast (congrArg APFMark.Words.St e) b) = false

end Seeker.Own281
