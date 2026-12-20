/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_the_two_twin_inputs_settle_opposite_their_starts_while_all_four_finished_phases_are_fixed
title: Five feedback rounds distinguish a withdrawal from its completion while fixing every held phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Five feedback rounds distinguish a withdrawal from its completion while fixing every held phase. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_partner_gates_raise_the_sign_with_no_new_record_and_preserve_the_common_orientation
import Theorems.Thm_APFSeeker_two_different_recoverable_starts_never_reach_two_different_rests_on_one_drive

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

theorem fixAll (p : Fin 4) (n : ℕ) : respond n (held p) = held p := by
  have e : level (command false (held p)) = held p := by
    fin_cases p <;> apply Prod.ext
    all_goals first | rfl | (funext j; fin_cases j <;> rfl)
  induction n with
  | zero => rfl
  | succ n ih => rw [respond,e,ih]

theorem stores : respond 5 earlyStage = held 3 := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem sustained (n : ℕ) :
    respond (n+5) earlyStage = held 3 ∧ respond (n+5) afterLow = held 1 := by
  have e : respond (n+5) earlyStage = held 3 := by
    change respond n (respond 5 earlyStage) = _
    rw [stores,fixAll]
  have a : afterLow = twin earlyStage := by
    have t := symmetric withdraw (held 1)
    rw [heldTwin] at t
    exact t
  refine ⟨e,?_⟩
  rw [a,twinResponse,e,heldTwin]
  rfl

theorem onFour (n : ℕ) :
    respond (n+5) earlyStage ≠ respond (n+5) (held 2) ∧
    respond (n+5) afterLow ≠ respond (n+5) (held 0) ∧
    ∀ i : Fin 4, respond (n+5) (held i) = held i := by
  rw [(sustained n).1,(sustained n).2,fixAll,fixAll]
  exact ⟨fun e => Bool.false_ne_true (congrArg Prod.fst e.symm),
    fun e => Bool.false_ne_true (congrArg Prod.fst e.symm),fun i => fixAll i _⟩

theorem cannotReplace (n : ℕ) :
    ¬∃ v, play v earlyStage = respond (n+5) earlyStage ∧
      play v (held 2) = respond (n+5) (held 2) := by
  rintro ⟨v,a,d⟩
  rw [(sustained n).1] at a
  rw [fixAll] at d
  exact (by decide : (3 : Fin 4) ≠ 2) (commonRest v a d)

end Seeker.Raw285
