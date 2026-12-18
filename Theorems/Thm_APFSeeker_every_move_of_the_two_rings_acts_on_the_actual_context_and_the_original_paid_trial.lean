/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_every_move_of_the_two_rings_acts_on_the_actual_context_and_the_original_paid_trial
title: Every installed ring move on the reached pair has an original execution with the complete bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Every installed ring move on the reached pair has an original execution with the complete bill. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RunsOfTheTwoRingsOnTheOriginalClockAndTheTestForABlankFeedbackCell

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem knockCtx (k : Fin 2) (r : Room) :
    context89 (stepRoom (.knock k) r).2 = knockAtCtx k (context89 r.2) :=
  Knock132.contextAction k r.2

theorem exchCtx (σ : Equiv.Perm (Fin 2)) (r : Room) :
    context89 (stepRoom (.exch σ) r).2 = permCtx σ (context89 r.2) := by
  have h := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have both : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  funext i
  simp only [stepRoom,permCtx,Function.comp_apply]
  rcases both (σ 0) with e|e <;> rcases both (σ 1) with f|f
  · exact False.elim (h (e.trans f.symm))
  · rw [if_pos e]
    rcases both i with rfl|rfl
    · rw [e]
    · rw [f]
  · rw [if_neg (show σ 0 ≠ 0 from fun z => by rw [z] at e; contradiction)]
    rcases both i with rfl|rfl
    · rw [e]
      exact (swapCtx r).1
    · rw [f]
      exact (swapCtx r).2
  · exact False.elim (h (e.trans f.symm))

theorem letterPaid (h : served C hr b w s a) (m : Move) :
    served C hr b (w.append (letter m)) (stepRoom m s) (phases m a) := by
  cases m with
  | knock k =>
    fin_cases k
    · exact firstPaid h
    · exact secondPaid h
  | exch σ =>
    by_cases e : σ 0 = 0
    · simpa only [letter,stepRoom,phases,if_pos e,Word.append_nil] using h
    · simpa only [letter,stepRoom,phases,if_neg e] using swapPaid h

theorem runPaid (h : served C hr b w s a) (t : List Move) :
    served C hr b (w.append (spell t)) (run t s) (turns t a) := by
  induction t with
  | nil => simpa only [spell,run,turns,Word.append_nil] using h
  | cons m t ih =>
    rw [spell,← Word.append_assoc]
    exact letterPaid ih m

theorem runGrid (t : List Move) (r : Room) : (run t r).1 = r.1 := by
  induction t with
  | nil => rfl
  | cons m t ih =>
    cases m with
    | knock => exact ih
    | exch =>
      simp only [run,stepRoom]
      split <;> exact ih

end Seeker.Own281
