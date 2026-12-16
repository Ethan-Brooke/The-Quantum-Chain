/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_whole_pulse_keeps_a_place_record_and_the_low_steps_start_unsettled
title: The whole pulse keeps one place record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The native fragment ledger and the unsettled-state restriction of record 115. The low updates have empty charge in each experiment.
statement: The high command keeps the place key. Neither interpretation of the low drift as the whole pulse or as its uncharged tail supplies the two protections simultaneously.
-/
import Definitions.Def_APFSeeker_TheReleaseOfASustainedInputOnTheServedRing
import Theorems.Thm_APFSeeker_the_interrupted_sign_recovers_exactly_on_the_same_next_knock

set_option autoImplicit false

namespace Seeker.Withdraw191

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


open Seeker.Sign189 (otherTick words travel)

theorem prices (k : ℕ) :
    charge (commands (waitLow k)) = ∅ ∧ charge (words (waitLow k)) = ∅ ∧
    charge (commands (pulse k)) = {inrE gTwo 0} ∧
    charge (words (pulse k)) = {inrE gTwo 0} := by
  have single : charge (Origin188.command 0) = ∅ ∧
      charge (Sign189.word 0) = ∅ := by
    change keptFrag gTwo gTwo gTwo (tick 0) ∪ ∅ = ∅ ∧
      keptFrag gTwo gTwo gTwo otherTick ∪ ∅ = ∅
    simp [Split150.keptTick,Sign189.otherKeys]
  have high : charge (Origin188.command 1) = {inrE gTwo 0} ∧
      charge (Sign189.word 1) = {inrE gTwo 0} := by
    change keptFrag gTwo gTwo gTwo (feedback 0) ∪
      (keptFrag gTwo gTwo gTwo (tick 0) ∪ (keptFrag gTwo gTwo gTwo (feedback 0) ∪ ∅)) =
      {inrE gTwo 0} ∧ keptFrag gTwo gTwo gTwo (feedback 0) ∪
      (keptFrag gTwo gTwo gTwo otherTick ∪ (keptFrag gTwo gTwo gTwo (feedback 0) ∪ ∅)) =
      {inrE gTwo 0}
    simp [Split150.keptFeedback,Split150.keptTick,Sign189.otherKeys]
    rfl
  have drift : charge (commands (waitLow k)) = ∅ ∧ charge (words (waitLow k)) = ∅ := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have h : waitLow (k+1) = 0 :: waitLow k := List.replicate_succ
      rw [h,commands,words,charge_append,charge_append,single.1,single.2,ih.1,ih.2]
      simp
  refine ⟨drift.1,drift.2,?_⟩
  change charge (commands (1 :: waitLow k)) = _ ∧ charge (words (1 :: waitLow k)) = _
  rw [commands,words,charge_append,charge_append,high.1,high.2,drift.1,drift.2]
  simp

theorem unfixed :
    ∀ p : Fin 4, p = 0 ∨ p = 2 →
      (∀ i ≤ 3, let x := run (eight p) (pulse i)
                eightStep false x ≠ x) ∧
      (∀ i ≤ 1, let x := travel (eight p) (pulse i)
                APFSib.EightMarks.step Wide184.wide false x ≠ x) := by
  intro p low
  constructor
  · intro i hi
    rcases low with rfl | rfl <;> interval_cases i <;> decide +kernel
  · intro i hi
    rcases low with rfl | rfl <;> interval_cases i <;> decide +kernel

theorem lightsAgain :
    ∀ p : Fin 4, p = 0 ∨ p = 2 →
      run (eight p) (pulse 4) = (fun _ => false) ∧
      run (eight p) (pulse 5) = (fun _ => true) ∧
      travel (eight p) (pulse 2) = (fun _ => false) := by
  intro p low
  rcases low with rfl | rfl <;> decide +kernel

end Seeker.Withdraw191
