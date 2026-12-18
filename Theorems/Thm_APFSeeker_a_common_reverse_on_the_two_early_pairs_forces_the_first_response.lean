/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_a_common_reverse_on_the_two_early_pairs_forces_the_first_response
title: After recovery one pair alone remains to protect, and a reverse on it suffices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: After recovery one pair alone remains to protect, and a reverse on it suffices. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_early_separations_and_two_rests_force_gate_zero_and_the_forward_cycle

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

theorem apart (p : Fin 4) : held p ≠ twin (held p) := by
  intro e
  have n : ∀ i : Fin 4, eight i 3 ≠ eight (i+2) 3 := by decide
  rw [heldTwin] at e
  exact n p (congrArg (fun t : Stage => t.2 3) e)

theorem rests (p : Fin 4) : atRest (held p) = true := by
  revert p
  decide +kernel

theorem onePair (v u : List Bool) {d e p : Fin 4}
    (l : play v (held 0) = held d) (r : play v (held 1) = held e)
    (later : play u (play v earlyStage) = held p)
    (keep : play v earlyStage ≠ play v (held 2)) :
    separate (drive v starts) := by
  refine ⟨?_,?_,?_,?_⟩
  · change play v (held 0) ≠ twin (play v (held 0))
    rw [l]
    exact apart _
  · change play v (held 1) ≠ twin (play v (held 1))
    rw [r]
    exact apart _
  · intro eq
    have k := (congrArg (play u) eq).trans (symmetric u (play v earlyStage))
    change play u (play v earlyStage) = twin (play u (play v earlyStage)) at k
    rw [later] at k
    exact apart p k
  · intro eq
    apply keep
    exact eq.trans ((symmetric v (held 0)).symm.trans (congrArg (play v) (heldTwin 0)))

theorem protectedResponse (v u : List Bool) {d e p : Fin 4}
    (l : play v (held 0) = held d) (r : play v (held 1) = held e)
    (later : play u (play v earlyStage) = held p)
    (keep : play v earlyStage ≠ play v (held 2)) :
    (play v earlyStage).2 0 = (play withdraw (play v (held 1))).2 0 ∧
    (∀ i : Fin 4, play v (held i) = held (i+d)) ∧
    ((d = 0 ∧ updates v ≤ 2) ∨ (d = 2 ∧ updates v = 8)) := by
  obtain ⟨k,b,f,h⟩ := forward v (onePair v u l r later keep)
    (by rw [l]; exact rests _) (by rw [r]; exact rests _)
  have z := l.symm.trans (f 0)
  rw [zero_add] at z
  have idx : ∀ a b : Fin 4, input a = input b → eight a 3 = eight b 3 → a = b := by decide
  have t := idx d k (congrArg Prod.fst z) (congrArg (fun t : Stage => t.2 3) z)
  rw [t]
  exact ⟨h,f,b⟩

theorem reverseSuffices (v u : List Bool) {d e p : Fin 4}
    (l : play v (held 0) = held d) (r : play v (held 1) = held e)
    (later : play u (play v earlyStage) = held p) (undo : Stage → Bool)
    (a : undo (play v earlyStage) = true) (b : undo (play v (held 2)) = false) :
    (play v earlyStage).2 0 = (play withdraw (play v (held 1))).2 0 :=
  (protectedResponse v u l r later
    (fun eq => Bool.false_ne_true (b.symm.trans ((congrArg undo eq).symm.trans a)))).1

end Seeker.Response284
