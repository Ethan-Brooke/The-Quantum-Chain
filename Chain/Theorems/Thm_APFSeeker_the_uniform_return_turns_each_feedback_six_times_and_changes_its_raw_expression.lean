/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_uniform_return_turns_each_feedback_six_times_and_changes_its_raw_expression
title: Returning every reading does not return the literal raw terms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Returning every reading does not return the literal raw terms. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_identical_local_returns_on_both_rings_fix_the_origin_and_restore_every_profile_on_repetition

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

theorem crossed (x : Form) :
    Form.cross (Form.cross (Form.cross (Form.cross (Form.cross (Form.cross x))))) ≠ x := by
  induction x with
  | cross a ih => exact fun h => ih (Form.cross.inj h)
  | _ => intro h; cases h

theorem six (s : Room) :
    let x := s.2.2 0
    (cycleEnd s).2.2 0 = Form.cross (Form.cross (Form.cross (Form.cross (Form.cross (Form.cross x))))) ∧ (cycleEnd s).2.2 9 = s.2.2 9 :=
  ⟨rfl,rfl⟩

theorem places (s : Room) :
    (exchangeRoom s).2.2 0 = s.2.2 9 ∧ (exchangeRoom s).2.2 9 = s.2.2 0 :=
  ⟨rfl,rfl⟩

theorem syntaxChanges (s : Room) :
    (uniformEnd s).2.2 0 ≠ s.2.2 0 ∧ (uniformEnd s).2.2 9 ≠ s.2.2 9 ∧ uniformEnd s ≠ s := by
  have h (y : Room) : (cycleEnd y).2.2 0 ≠ y.2.2 0 := by
    rw [(six y).1]
    exact crossed _
  have a : (uniformEnd s).2.2 0 ≠ s.2.2 0 := by
    unfold uniformEnd
    rw [(places _).1,(six _).2,(places _).2]
    exact h s
  refine ⟨a,?_,fun e => a (congrArg (fun t : Room => t.2.2 0) e)⟩
  have z := h (exchangeRoom (cycleEnd s))
  rw [(places _).1,(six _).2] at z
  unfold uniformEnd
  rw [(places _).2]
  exact z

end Seeker.Orient283
