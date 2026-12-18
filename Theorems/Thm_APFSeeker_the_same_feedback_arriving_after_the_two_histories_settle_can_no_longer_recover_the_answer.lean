/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_the_same_feedback_arriving_after_the_two_histories_settle_can_no_longer_recover_the_answer
title: The feedback must act in time and cannot retrieve a past sign from the merged profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The feedback must act in time and cannot retrieve a past sign from the merged profiles. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_feedback_posts_the_old_answer_on_gate_five_and_the_native_receiver_reads_it_at_the_original_price
import Theorems.Thm_APFSeeker_ordinary_common_settlement_preserves_raw_history_and_forgets_the_old_paid_answer

set_option autoImplicit false

namespace Seeker.Raw285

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}

theorem delayed (h : served C hr b w s (1,1)) (n : ℕ) :
    let l := (left w waitThree).append (series n)
    let r := (control w waitThree).append (series n)
    let x := receiving n (finish waitThree (finish withdraw s))
    let y := receiving n (finish waitThree (after 0 s))
    served C hr b l x (2,1) ∧ served C hr b r y (2,1) ∧
    joined C hr b l r x y ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,l.append checkFive⟩ := by
  obtain ⟨x,_,z,g⟩ := comparison h waitThree
  rw [settleFirst.1] at x
  rw [stutter] at z
  have a := seriesCut x n
  have d := seriesCut z n
  rw [fixAll] at a d
  refine ⟨a,d,identical a d ((grid n _).trans (g.trans (grid n _).symm)),?_⟩
  intro i
  exact Bool.false_ne_true ((show (held 2).2 5 = false from rfl).symm.trans
    ((readCut a 5).1.mp i))

theorem restInvisible (h : served C hr b w s (1,1)) (n : ℕ) :
    joined C hr b w (w.append (series n)) s (receiving n s) := by
  have a := seriesCut (start h) n
  rw [fixAll] at a
  exact identical (start h) a (grid n s).symm

theorem sameOnHeld {p : Fin 4} (h : served C hr b w s (p,1)) (n : ℕ) :
    joined C hr b (w.append (program waitThree)) (w.append (series n))
      (finish waitThree s) (receiving n s) := by
  have a := seriesCut (start h) n
  have d := continueCut (start h) waitThree
  rw [fixAll] at a
  rw [stutter] at d
  exact identical d a ((many waitThree s (h.2.1 0)).2.2.1.trans (grid n s).symm)

end Seeker.Raw285
