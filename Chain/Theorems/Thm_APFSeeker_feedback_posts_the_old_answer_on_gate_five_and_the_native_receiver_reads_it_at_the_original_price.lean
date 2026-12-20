/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_feedback_posts_the_old_answer_on_gate_five_and_the_native_receiver_reads_it_at_the_original_price
title: A single fixed extension gives different paid futures and an actual later gate test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A single fixed extension gives different paid futures and an actual later gate test. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_native_feedback_sweep_executes_after_every_served_cut_on_the_original_three_keys
import Theorems.Thm_APFSeeker_the_two_twin_inputs_settle_opposite_their_starts_while_all_four_finished_phases_are_fixed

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

theorem probe {u : LocalWord} {t : Room} (x : cut C hr b w s (held 3))
    (z : cut C hr b u t (held 2)) :
    Complete C hr b (w.append checkFive) s ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,u.append checkFive⟩ ∧
    charge (u.append checkFive) = keys ∧ residual C s ≠ residual C t := by
  have yes := (readCut x 5).2.1 rfl
  have no : ¬InClass C gTwo (launch b) ⟨gTwo,u.append checkFive⟩ :=
    fun e => Bool.false_ne_true ((show (held 2).2 5 = false from rfl).symm.trans ((readCut z 5).1.mp e))
  refine ⟨yes,no,(readCut z 5).2.2,?_⟩
  intro eq
  have m := Cells151.fromPrefix C _ _ _ x.1.1 x.1.2.2.2.1
  have n := Cells151.fromPrefix C _ _ _ z.1.1 z.1.2.2.2.1
  exact no ((iff_of_eq (congrFun (m.trans (eq.trans n.symm)) ⟨gTwo,checkFive⟩)).mp yes.2.1)

theorem capture (h : served C hr b w s (1,1)) (n : ℕ) :
    let x := finish withdraw s
    let y := after 0 s
    let l := (w.append (program withdraw)).append (series (n+5))
    let r := (latePrefix w).append (series (n+5))
    let a := receiving (n+5) x
    let d := receiving (n+5) y
    served C hr b l a (3,1) ∧ served C hr b r d (2,1) ∧
    Complete C hr b (l.append checkFive) a ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,r.append checkFive⟩ ∧
    charge (r.append checkFive) = keys ∧ residual C a ≠ residual C d := by
  obtain ⟨x,z,_⟩ := earlyPair h
  have u := seriesCut x (n+5)
  have v := seriesCut z (n+5)
  rw [(sustained n).1] at u
  rw [fixAll] at v
  exact ⟨u,v,probe u v⟩

theorem serialCapture (h : served C hr b w s (1,1)) (n : ℕ) :
    let x := finish withdraw s
    let l := (earlyPrefix w).append (series (n+5))
    let a := receiving (n+5) x
    Complete C hr b (earlyPrefix w) x ∧ served C hr b l a (3,1) ∧
    served C hr b (l.append checkFive) a (3,1) := by
  obtain ⟨x,_,_,p,_⟩ := earlyPair h
  have u := seriesCut (show cut C hr b (earlyPrefix w) _ earlyStage from ⟨p,x.2⟩) (n+5)
  rw [(sustained n).1] at u
  exact ⟨p,u,(readCut u 5).2.1 rfl,u.2⟩

end Seeker.Raw285
