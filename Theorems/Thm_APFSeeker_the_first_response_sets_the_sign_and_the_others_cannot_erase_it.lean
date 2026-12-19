/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_the_first_response_sets_the_sign_and_the_others_cannot_erase_it
title: The first source update sets the partner sign and simultaneous completion takes four beats
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The first source update sets the partner sign and simultaneous completion takes four beats. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_bit_reporting_completed_turns_forces_the_immediate_response_on_the_live_outputs

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

theorem startFlag (p : Fin 4) (a b : Bool) :
    flag (some a) (play withdraw (held p)) b = (b || a) := by
  cases a
  · exact (Bool.or_false b).symm
  · have h := immediate detect ((uniqueRule detect).mpr rfl) p b
    exact h.trans (Bool.or_true b).symm

theorem stays (a b : Bool) (r : Stage) :
    flag (some a) r (b || a) = (b || a) := by
  cases a <;> cases b <;> rfl

theorem fixedStage (p : Fin 4) : command false (held p) = held p := by
  fin_cases p <;> refine Prod.ext rfl ?_
  all_goals funext j; fin_cases j <;> rfl

theorem noAlarm (p : Fin 4) (a b : Bool) :
    flag (some a) (held p) b = b := by
  cases a
  · rfl
  · exact quiet detect ((uniqueRule detect).mpr rfl) p b

theorem matching (p : Fin 4) :
    command false (command false (command false (play withdraw (held p)))) = held (p+1) :=
  sourceFinish p 0

theorem pairedFirst (p q : Fin 4) (a : Bool) :
    pairStep a (command true (held p)) (held q) =
      (play withdraw (held p),command false (input q || a,(held q).2)) := by
  refine Prod.ext rfl ?_
  change command false (flag (some a) (play withdraw (held p)) (input q),(held q).2) = _
  rw [startFlag]

theorem table (p q : Fin 4) (a : Bool) :
    pairStep a (held p) (held q) = (held p,held q) ∧
    let f := fun z : Stage × Stage => pairStep a z.1 z.2
    f^[4] (command true (held p),held q) =
      (held (p+1),held (target (input q || a) q)) := by
  constructor
  · simp only [pairStep,fixedStage,noAlarm,Prod.mk.eta]
  · let r := play withdraw (held p)
    let d := input q || a
    let t : Stage := (d,(held q).2)
    let f := fun z : Stage × Stage => pairStep a z.1 z.2
    change f (f (f (pairStep a (command true (held p)) (held q)))) = _
    rw [pairedFirst]
    have k (x y : Stage) (h : y.1 = d) :
        f (x,y) = (command false x,command false y) := by
      change (command false x,command false (flag (some a) (command false x) y.1,y.2)) = _
      rw [h,show flag (some a) (command false x) d = d from stays a (input q) _]
      rw [← h,Prod.mk.eta]
    rw [k r (command false t) rfl,k _ (command false (command false t)) rfl,
      k _ (command false (command false (command false t))) rfl]
    exact Prod.ext (matching p) (partnerFinish d q).1

end Seeker.Raw288
