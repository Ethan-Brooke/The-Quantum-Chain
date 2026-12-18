/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_the_same_paid_test_recovers_the_old_answer_after_any_fixed_run_on_the_two_actual_orders
title: One fixed sequence keeps the earlier distinction on either actual order with the whole original bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: One fixed sequence keeps the earlier distinction on either actual order with the whole original bill. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_eight_repetitions_of_every_run_restore_the_two_held_phases_and_the_entire_paid_future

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

theorem preserved (d : Distinction C hr b u v x y) (t : List Move) :
    residual C (run t x) ≠ residual C (run t y) := by
  intro e
  have p := injective t (Frame194.recover (runPaid d.1 t) (runPaid d.2.1 t) e)
  exact (show (0 : Fin 4) ≠ 3 by decide) (congrArg Prod.fst p)

theorem separate (d : Distinction C hr b u v x y) (t : List Move) :
    let l := u.append (spell t)
    let r := v.append (spell t)
    let q := repeatWord (spell t) 7
    served C hr b l (run t x) (turns t (0,3)) ∧
    served C hr b r (run t y) (turns t (3,0)) ∧
    (run t x).1 = (run t y).1 ∧ residual C (run t x) ≠ residual C (run t y) ∧
    joined C hr b u (l.append q) x ((run t)^[7] (run t x)) ∧
    joined C hr b v (r.append q) y ((run t)^[7] (run t y)) ∧
    Complete C hr b (offer (l.append q)) ((run t)^[7] (run t x)) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,offer (r.append q)⟩ ∧
    charge (offer (r.append q)) = keys := by
  have a := restore d.1 t
  have c := restore d.2.1 t
  exact ⟨runPaid d.1 t,runPaid d.2.1 t,
    (runGrid t x).trans (d.2.2.1.trans (runGrid t y).symm),preserved d t,a.2,c.2,
    (fixedRead a.1).2.1 rfl,fun h => Bool.false_ne_true ((fixedRead c.1).1.mp h),
    (fixedRead c.1).2.2⟩

end Seeker.Own281
