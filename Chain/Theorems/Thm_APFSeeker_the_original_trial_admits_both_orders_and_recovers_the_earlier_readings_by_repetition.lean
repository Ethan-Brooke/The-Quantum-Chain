/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_original_trial_admits_both_orders_and_recovers_the_earlier_readings_by_repetition
title: A literal return at the full B06 origin separates the orders on the original three addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: A literal return at the full B06 origin separates the orders on the original three addresses. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_first_changed_gate_is_a_paid_test_before_the_ordinary_knock_finishes
import Theorems.Thm_APFSeeker_the_uniform_return_turns_each_feedback_six_times_and_changes_its_raw_expression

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


theorem trial (h : served C hr b w s (0,0)) (raw : insideEnd s = s) :
    let u := (w.append both).append insideWord
    let v := (w.append insideWord).append both
    let x := insideEnd (next s)
    let y := next (insideEnd s)
    served C hr b (w.append insideWord) s (0,0) ∧
    joined C hr b w (w.append insideWord) s s ∧
    joined C hr b w (w.append uniformWord) s (uniformEnd s) ∧ uniformEnd s ≠ s ∧
    served C hr b u x (3,3) ∧ served C hr b v y (1,1) ∧
    residual C x ≠ residual C y ∧ ¬InClass C gTwo (launch b) ⟨gTwo,offer u⟩ ∧
    Complete C hr b (offer v) y ∧ charge (offer u) = keys := by
  have c : served C hr b (w.append insideWord) s (0,0) := by
    have z := insidePaid h
    rw [raw] at z
    exact z
  obtain ⟨l,r,e,_⟩ := oppositeOrders h
  obtain ⟨lp,_,f⟩ := fixedRead l
  have neg : ¬opens (3,3) := by unfold opens; decide
  have pos : opens (1,1) := by unfold opens; decide
  exact ⟨c,Own281.samePhase h c rfl,atOrigin h,(syntaxChanges s).2.2,l,r,e,
    fun i => neg (lp.mp i),(fixedRead r).2.1 pos,f⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let s := source home
    let w := (startLeg 0 0).append resetWord
    served C hr b w s (0,0) ∧ charge insideWord = ∅ ∧
    ∀ n : ℕ,
      let u := w.append (laps101 n)
      let t := room101 n s
      let l := (u.append both).append insideWord
      let r := (u.append insideWord).append both
      served C hr b u t (0,0) ∧ insideEnd t = t ∧
      served C hr b (u.append insideWord) t (0,0) ∧
      joined C hr b u (u.append uniformWord) t (uniformEnd t) ∧ uniformEnd t ≠ t ∧
      served C hr b l (insideEnd (next t)) (3,3) ∧
      served C hr b r (next (insideEnd t)) (1,1) ∧
      residual C (insideEnd (next t)) ≠ residual C (next (insideEnd t)) ∧
      ¬InClass C gTwo (launch b) ⟨gTwo,offer l⟩ ∧
      Complete C hr b (offer r) (next (insideEnd t)) ∧ charge (offer l) = keys := by
  obtain ⟨_,base⟩ := originalPair C hc hr
  obtain ⟨first,h⟩ := base b
  have p := resetPaid h
  refine ⟨first,p,noKey,?_⟩
  intro n
  have k := Way278.flyPaid p n
  have fixed : insideEnd (room101 n (source home)) = room101 n (source home) := by
    have e := congrArg Prod.snd (literal home)
    exact Prod.ext rfl e
  obtain ⟨r,_,rest⟩ := trial k fixed
  exact ⟨k,fixed,r,rest⟩

theorem earlyNamed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    let v := [true,false]
    let q := readCell (.inr (Timed150.j 0 0))
    served C hr b w s (1,1) ∧
    Complete C hr b ((w.append (program v)).append insideWord) (insideEnd (finish v s)) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,((w.append (program v)).append insideWord).append q⟩ ∧
    Complete C hr b (((w.append insideWord).append (program v)).append q)
      (finish v (insideEnd s)) := by
  have start := ((named C hc hr b).2.2.2 n).1
  have a := commonPaid start
  obtain ⟨x,_,_,_,y,z,_⟩ := early a
  exact ⟨a,x,y,z⟩

end Seeker.Orient283
