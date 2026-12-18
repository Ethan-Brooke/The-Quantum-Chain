/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_first_changed_gate_is_a_paid_test_before_the_ordinary_knock_finishes
title: An original positive continuation sees the first gate after one interrupted update
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: An original positive continuation sees the first gate after one interrupted update. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_gate_exchange_and_the_interrupted_native_drives_give_the_same_paid_continuations
import Theorems.Thm_APFSeeker_one_intermediate_update_decides_the_sense_of_a_held_gate_permutation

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem gateAtCut (h : Complete C hr b w s) :
    let q := w.append (readCell (.inr (Timed150.j 0 0)))
    let ok := (context89 s.2 0).2 0 = true
    (InClass C gTwo (launch b) ⟨gTwo,q⟩ ↔ ok) ∧ (ok → Complete C hr b q s) ∧
      charge q = keys := by
  have r := Cells151.completeRead C hr b w s h (.inr (Timed150.j 0 0))
  have bit : Cells151.bit s (.inr (Timed150.j 0 0)) = (context89 s.2 0).2 0 := Timed150.rawGate 0 0 s
  rw [bit] at r
  exact r

theorem early (h : served C hr b w s (1,1)) :
    let v := [true,false]
    let u := (w.append (program v)).append insideWord
    let z := (w.append insideWord).append (program v)
    let x := insideEnd (finish v s)
    let y := finish v (insideEnd s)
    let read := readCell (.inr (Timed150.j 0 0))
    Complete C hr b u x ∧ Complete C hr b z y ∧
    (context89 x.2 0).2 0 = false ∧ (context89 y.2 0).2 0 = true ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,u.append read⟩ ∧
    Complete C hr b (z.append read) y ∧ charge (u.append read) = keys := by
  let v := [true,false]
  obtain ⟨_,_,_,lists,_,left⟩ := many v s (h.2.1 0)
  have a := insideComplete (allCuts h v) (by rw [lists]; exact h.2.1)
  have p := insidePaid h
  have b' := allCuts p v
  have right := (many v (insideEnd s) (p.2.1 0)).2.2.2.2.2
  have off : (context89 (insideEnd (finish v s)).2 0).2 0 = false := by
    rw [onRing,left,show context89 s.2 0 = held 1 from h.2.2.1]
    exact mismatch.1
  have on : (context89 (finish v (insideEnd s)).2 0).2 0 = true := by
    rw [right,show context89 (insideEnd s).2 0 = held (-1) from p.2.2.1]
    exact mismatch.2
  obtain ⟨l,_,f⟩ := gateAtCut a
  exact ⟨a,b',off,on,fun e => Bool.false_ne_true (off.symm.trans (l.mp e)),
    (gateAtCut b').2.1 on,f⟩

end Seeker.Orient283
