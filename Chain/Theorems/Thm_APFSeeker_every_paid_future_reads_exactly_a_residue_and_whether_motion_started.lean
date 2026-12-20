/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_every_paid_future_reads_exactly_a_residue_and_whether_motion_started
title: Equality of all paid futures is precisely equality of two history readings after clearing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: Equality of all paid futures is precisely equality of two history readings after clearing. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_held_pair_remembers_the_turn_count_modulo_four_and_one_occurrence_bit

set_option autoImplicit false

namespace Seeker.Raw289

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem measured (h : served C hr b w s (p,q)) (t u : List Bool) :
    let x := cleared s
    let v := w.append clearW
    let l := v.append (history true t)
    let r := v.append (history true u)
    let y := doneAt true t x
    let z := doneAt true u x
    (residual C y = residual C z ↔ knocks t % 4 = knocks u % 4 ∧ occurs t = occurs u) ∧
    (joined C hr b l r y z ↔ knocks t % 4 = knocks u % 4 ∧ occurs t = occurs u) := by
  have a := (armedRun h true t).1
  have d := (armedRun h true u).1
  have f := (identicalSource (cleared s) true t).2.trans
    (identicalSource (cleared s) true u).2.symm
  have fwd := fun e => (exactPair p q t u).mp (Frame194.recover a d e)
  have rev (e : knocks t % 4 = knocks u % 4 ∧ occurs t = occurs u) :
      joined C hr b ((w.append clearW).append (history true t))
        ((w.append clearW).append (history true u)) (doneAt true t (cleared s))
        (doneAt true u (cleared s)) := by
    rw [(exactPair p q t u).mpr e] at a
    exact Own281.samePhase a d f
  exact ⟨⟨fwd,fun e => (rev e).2.2.2.1⟩,⟨fun e => fwd e.2.2.2.1,rev⟩⟩

theorem closed (h : served C hr b w s (p,q)) (t : List Bool) (e : knocks t % 4 = 0) :
    joined C hr b (w.append clearW) ((w.append clearW).append (history true t))
      (cleared s) (doneAt true t (cleared s)) ↔ occurs t = false := by
  have k := (measured h [] t).2
  simp only [history,Word.append_nil,doneAt,occurs,knocks,e,Nat.zero_mod,true_and] at k
  exact k.trans eq_comm

end Seeker.Raw289
