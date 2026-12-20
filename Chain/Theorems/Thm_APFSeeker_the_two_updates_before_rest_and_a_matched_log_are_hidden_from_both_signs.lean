/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_the_two_updates_before_rest_and_a_matched_log_are_hidden_from_both_signs
title: The two updates before rest and a matched log are hidden from both signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: The eight pairs close under the two moves up to equality. The two six-command orders agree at every output cut. A turn on the two outputs changes the later test.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_EightPairsAndTheirSuccessorsUnderTheTwoRingCommands

set_option autoImplicit false

namespace Seeker.Timing299

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached atPhase)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open APFSib.E4Ring (ofCode rawMarks37)
open APFSib.Predictor (SameFuture)

open APFSib.E4Ring (move)

private theorem transition (a : Bool) (i : Fin 8) :
    let x := move a (ofCode (pairAt i).1)
    let y := move a (ofCode (pairAt i).2)
    let q := pairAt (follows a i)
    x = y ∨ (x = ofCode q.1 ∧ y = ofCode q.2) := by
  cases a <;> fin_cases i
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inl (Prod.ext rfl (funext (by decide +kernel)))
  · exact Or.inr ⟨Prod.ext rfl (funext (by decide +kernel)), Prod.ext rfl (funext (by decide +kernel))⟩
  · exact Or.inl (Prod.ext rfl (funext (by decide +kernel)))
  · exact Or.inl (Prod.ext rfl (funext (by decide +kernel)))
  · exact Or.inl (Prod.ext rfl (funext (by decide +kernel)))
  · exact Or.inl (Prod.ext rfl (funext (by decide +kernel)))
  · exact Or.inl (Prod.ext rfl (funext (by decide +kernel)))

private theorem invariant (w : List Bool) (i : Fin 8) :
    rawMarks37 (APFSib.Predictor.run move w (ofCode (pairAt i).1)) =
    rawMarks37 (APFSib.Predictor.run move w (ofCode (pairAt i).2)) := by
  induction w generalizing i with
  | nil => fin_cases i <;> rfl
  | cons a w ih =>
    simp only [APFSib.Predictor.run]
    rcases transition a i with h|⟨l,r⟩
    · rw [h]
    · rw [l,r]
      exact ih (follows a i)

theorem blind :
    SameFuture move rawMarks37 (ofCode 146) (ofCode 148) ∧
    SameFuture move rawMarks37 (ofCode 150) (ofCode 148) ∧
    SameFuture move rawMarks37 (ofCode 255) (ofCode 238) :=
  ⟨fun w => invariant w 0,fun w => invariant w 3,fun w => invariant w 1⟩

theorem codes :
    circuit (returning 2) = ofCode 146 ∧ circuit (returning 3) = ofCode 150 ∧
    circuit (returning 4) = ofCode 148 ∧ circuit early = ofCode 255 ∧
    circuit late = ofCode 238 ∧ circuit (early ++ [0]) = ofCode 0 ∧
    circuit (late ++ [0]) = ofCode 0 ∧
    circuit (returning 2 ++ [0,0]) = ofCode 148 ∧
    circuit (returning 3 ++ [0]) = ofCode 148 ∧
    circuit (returning 4 ++ [0]) = ofCode 148 ∧
    circuit (returning 4 ++ [0,0]) = ofCode 148 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals exact Prod.ext rfl (funext (by decide +kernel))

theorem answers :
    answer (returning 2) (intervene 3) = false ∧
    answer (returning 3) (intervene 3) = false ∧
    answer (returning 4) (intervene 3) = true ∧
    answer early (intervene 2) = true ∧ answer late (intervene 2) = false := by
  decide +kernel

theorem matching :
    early.length = late.length ∧ early ≠ late ∧
    (∀ c : Fin 3, early.count c = late.count c) ∧
    (∀ k : Fin 7, outputs (early.take k.val) = outputs (late.take k.val)) := by
  decide +kernel

end Seeker.Timing299
