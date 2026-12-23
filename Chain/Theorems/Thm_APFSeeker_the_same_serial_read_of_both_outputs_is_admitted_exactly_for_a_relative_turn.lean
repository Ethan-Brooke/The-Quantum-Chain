/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_same_serial_read_of_both_outputs_is_admitted_exactly_for_a_relative_turn
title: The paid first read always succeeds and the second succeeds exactly when one arm turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The paid first read always succeeds and the second succeeds exactly when one arm turns. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_original_reads_test_the_actual_output_cells_without_consuming_them
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_the_raw_meeting_gives_two_live_outputs_only_when_just_one_bank_turns

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem askFlag (p : Persistence307.paid C hr x w s) (d : Bool) :
    (InClass C gTwo x ⟨gTwo,w.append (read d)⟩ ↔ lit s d = true) ∧
    (lit s d = true → Persistence307.paid C hr x (w.append (read d)) (seen d s)) := by
  have go (h : lit s d = true) :=
    attach p (read d) (seen d s).2 ((readRuns d s (seen d s)).mpr ⟨h,rfl⟩)
      (fun i => (ownRead d s i).trans h) (readCost d)
  refine ⟨⟨?_,fun ok => (go ok).2.1⟩,go⟩
  rintro ⟨⟨z,runZ⟩,_⟩
  obtain ⟨t,e,r⟩ := (executes_append step w (read d) x z).mp runZ
  have eq := (Pair083.reached83 _ e).symm.trans (Pair083.reached83 _ p.1)
  subst t
  exact ((readRuns d s z).mp r).1

theorem serial (p : paid C hr x w s) (a b : Bool) :
    let y := marked a b s
    let t := seen false y
    Persistence307.paid C hr x ((viewed w a b).append (read false)) t ∧
    (InClass C gTwo x ⟨gTwo,run w a b⟩ ↔ a ≠ b) ∧
    (a ≠ b → Persistence307.paid C hr x (run w a b) (seen true t)) := by
  intro y t
  obtain ⟨pos,second⟩ := answers a b s p.2.2.1.2.2
  have g := (askFlag (paidCuts p a b).2.2 false).2 pos
  obtain ⟨test,yes⟩ := askFlag g true
  have h : lit t true = true ↔ a ≠ b := by
    rw [show lit t true = lit y true from (readPreserves y false true).2.1,second]
    exact decide_eq_true_iff
  exact ⟨g,test.trans h,fun e => yes (h.mpr e)⟩

end Seeker.Meet317
