/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_every_relative_drive_that_keeps_the_four_pairs_apart_lies_in_the_three_start_table
title: The four distinctions cannot be recovered by a common remaining schedule once merged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The four distinctions cannot be recovered by a common remaining schedule once merged. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_transition_certificate_covers_every_update_whose_two_early_pairs_remain_distinct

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

theorem prior (v : List Bool) (r : Three) (h : separate (drive v r)) :
    separate r := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨fun e => a ?_,fun e => b ?_,fun e => c ?_,fun e => d ?_⟩
  · exact (congrArg (play v) e).trans (symmetric v r.1)
  · exact (congrArg (play v) e).trans (symmetric v r.2.1)
  · exact (congrArg (play v) e).trans (symmetric v r.2.2)
  · exact (congrArg (play v) e).trans (symmetric v r.1)

theorem inductionStep (v : List Bool) (r : Three) (n : ℕ) (start : live r n)
    (h : separate (drive v r)) : live (drive v r) (n + updates v) := by
  induction v generalizing r n with
  | nil => exact start
  | cons c v ih =>
    obtain ⟨b,i,rfl,rfl⟩ := start
    have k : separate (drive v (drive [c] (row b i))) := h
    cases c
    · have step := transition b i (prior v _ k)
      rw [updates,← Nat.add_assoc,Nat.add_right_comm]
      exact ih _ _ step k
    · have t : drive [true] (row b i) = row (!b) i := rfl
      exact ih _ _ ⟨!b,i,t,rfl⟩ k

theorem beginRow : starts = row false 0 := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
  all_goals funext i; fin_cases i <;> rfl

theorem table (v : List Bool) (h : separate (drive v starts)) :
    live (drive v starts) (updates v) ∧ updates v ≤ 13 := by
  have k := inductionStep v starts 0 ⟨false,0,beginRow,rfl⟩ h
  rw [Nat.zero_add] at k
  refine ⟨k,?_⟩
  obtain ⟨_,j,_,e⟩ := k
  rw [e]
  exact bound j

end Seeker.Response284
