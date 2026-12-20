/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_the_original_receiver_can_read_all_three_starts_under_one_full_budget
title: The paid gate-one question distinguishes the early start from the second rest on the same receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The paid gate-one question distinguishes the early start from the second rest on the same receiver. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_raw_cuts_with_the_same_intermediate_readings_keep_the_same_complete_future
import Theorems.Thm_APFSeeker_the_wait_is_invisible_at_every_rest_and_identifies_the_first_response_with_phase_two

set_option autoImplicit false

namespace Seeker.Response284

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem earlyPair (h : served C hr b w s (1,1)) :
    let t := finish withdraw s
    let u := w.append (program withdraw)
    let z := w.append (nativeWord 0)
    cut C hr b u t earlyStage ∧ cut C hr b z (after 0 s) (held 2) ∧
    t.1 = (after 0 s).1 ∧
    Complete C hr b (u.append readSecond) t ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,z.append readSecond⟩ ∧
    charge (z.append readSecond) = keys ∧
    residual C t ≠ residual C (after 0 s) := by
  have l := continueCut (start h) withdraw
  have r : cut C hr b (w.append (nativeWord 0)) (after 0 s) (held 2) := firstPaid h
  have yes := (readCut l 1).2.1 firstInput.2.2.1
  have no : ¬InClass C gTwo (launch b) ⟨gTwo,(w.append (nativeWord 0)).append readSecond⟩ :=
    fun i => Bool.false_ne_true (firstInput.2.2.2.symm.trans ((readCut r 1).1.mp i))
  refine ⟨l,r,(many withdraw s (h.2.1 0)).2.2.1,yes,no,(readCut r 1).2.2,?_⟩
  intro eq
  have m := Cells151.fromPrefix C _ _ _ l.1.1 l.1.2.2.2.1
  have n := Cells151.fromPrefix C _ _ _ r.1.1 r.1.2.2.2.1
  exact no ((iff_of_eq (congrFun (m.trans (eq.trans n.symm)) ⟨gTwo,readSecond⟩)).mp yes.2.1)

theorem comparison (h : served C hr b w s (1,1)) (v : List Bool) :
    cut C hr b (left w v) (finish v (finish withdraw s)) (play v earlyStage) ∧
    cut C hr b (right w v) (finish withdraw (finish v s)) (play withdraw (play v (held 1))) ∧
    cut C hr b (control w v) (finish v (after 0 s)) (play v (held 2)) ∧
    (finish v (finish withdraw s)).1 = (finish v (after 0 s)).1 := by
  obtain ⟨x,y,g,_⟩ := earlyPair h
  exact ⟨continueCut x v,continueCut (continueCut (start h) v) withdraw,continueCut y v,
    (many v _ (x.2.1 0)).2.2.1.trans
      (g.trans (many v _ (y.2.1 0)).2.2.1.symm)⟩

end Seeker.Response284
