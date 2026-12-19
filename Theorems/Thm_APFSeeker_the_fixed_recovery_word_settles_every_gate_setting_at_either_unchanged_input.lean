/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_the_fixed_recovery_word_settles_every_gate_setting_at_either_unchanged_input
title: One word settles both drives
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: A fixed sequence of twenty-four ordinary updates and turns takes the eight gates to phase two or phase three, according to the unchanged input.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_ordinary_update_and_output_turn_has_an_empty_kept_set

set_option autoImplicit false

namespace Seeker.Recovery302
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

variable {C : NNReal} {n : Fin 4}

theorem pack (g : Gates) :
    ![g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7] = g := by
  funext i
  fin_cases i <;> rfl

theorem prefixLow : ∀ a b c d e f g h : Bool,
    let s := course false ![a,b,c,d,e,f,g,h] opening
    (∀ i : Fin 8, s i = (ofCode 255).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 0).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 73).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 148).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 105).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 150).2 i) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem collapseLow (g : Gates) :
    course false g recover = eight 2 := by
  have e := prefixLow (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)
  rw [pack] at e
  change course false g (opening ++ remaining) = _
  have split : course false g (opening ++ remaining) =
      course false (course false g opening) remaining := List.foldl_append
  rw [split]
  rcases e with e|e|e|e|e|e <;> rw [funext e] <;>
    exact funext (by decide +kernel)

theorem prefixHigh : ∀ a b c d e f g h : Bool,
    let s := course true ![a,b,c,d,e,f,g,h] opening
    (∀ i : Fin 8, s i = (ofCode 0).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 238).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 100).2 i) ∨
    (∀ i : Fin 8, s i = (ofCode 138).2 i) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem collapseHigh (g : Gates) :
    course true g recover = eight 3 := by
  have e := prefixHigh (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7)
  rw [pack] at e
  change course true g (opening ++ remaining) = _
  have split : course true g (opening ++ remaining) =
      course true (course true g opening) remaining := List.foldl_append
  rw [split]
  rcases e with e|e|e|e <;> rw [funext e] <;>
    exact funext (by decide +kernel)

theorem allSettings (a : Bool) (g : Gates) :
    (a,course a g recover) = fieldAt (target a) := by
  cases a
  · exact Prod.ext rfl (collapseLow g)
  · exact Prod.ext rfl (collapseHigh g)

end Seeker.Recovery302
