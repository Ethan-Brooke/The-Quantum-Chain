/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_two_different_recoverable_starts_never_reach_two_different_rests_on_one_drive
title: Any common finite relative drive settling both stages gives the same held phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Any common finite relative drive settling both stages gives the same held phase. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_start_table_checks_both_sign_levels_and_has_no_double_rest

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

theorem successor (b : Bool) (i : Index)
    (h : safe (command false (first b i)) (command false (last b i))) :
    ∃ j, command false (first b i) = first b j ∧ command false (last b i) = last b j := by
  obtain ⟨k,j,e⟩ : ∃ k j, links b i = (k,j) := ⟨_,_,rfl⟩
  have t := edgesOK b i.1 i.2
  change ∀ l, edgeCheck b i l = true at t
  rcases k with _|⟨_|⟨_|k⟩⟩
  · simp only [edgeCheck,e,Bool.and_eq_true,beq_iff_eq] at t
    exact ⟨j,Prod.ext rfl (funext (fun l => (t l).1)),Prod.ext rfl (funext (fun l => (t l).2))⟩
  · simp only [edgeCheck,e,beq_iff_eq] at t
    exact False.elim (h.1 (Prod.ext rfl (funext t)))
  · simp only [edgeCheck,e,beq_iff_eq] at t
    exact False.elim (h.2.1 (Prod.ext rfl (funext t)))
  · simp only [edgeCheck,e,beq_iff_eq] at t
    exact False.elim (h.2.2 (Prod.ext rfl (funext t)))

theorem beforeDrive (v : List Bool) (x y : Stage)
    (h : safe (play v x) (play v y)) : safe x y :=
  ⟨fun e => h.1 (congrArg (play v) e),
    fun e => h.2.1 ((congrArg (play v) e).trans (symmetric v x)),
    fun e => h.2.2 ((congrArg (play v) e).trans (symmetric v y))⟩

theorem cannotStop (v : List Bool) (b : Bool) (i : Index)
    (h : safe (play v (first b i)) (play v (last b i)))
    (a : atRest (play v (first b i)) = true)
    (d : atRest (play v (last b i)) = true) : False := by
  induction v generalizing b i with
  | nil =>
    have t : noStop b i = true := staysMoving b i.1 i.2
    change atRest (first b i) = true at a
    change atRest (last b i) = true at d
    simp only [noStop,a,d] at t
    contradiction
  | cons c v ih =>
    cases c
    · rw [play,play] at h
      obtain ⟨j,p,q⟩ := successor b i (beforeDrive v _ _ h)
      rw [p,q] at h
      rw [play,p] at a
      rw [play,q] at d
      exact ih b j h a d
    · exact ih (!b) i h a d

theorem commonRest (v : List Bool) {p q : Fin 4}
    (a : play v earlyStage = held p) (d : play v (held 2) = held q) : p = q := by
  have x : earlyStage = first false (0,0) := by
    refine Prod.ext rfl ?_
    funext j
    fin_cases j <;> rfl
  have y : held 2 = last false (0,0) := by
    refine Prod.ext rfl ?_
    funext j
    fin_cases j <;> rfl
  rw [x] at a
  rw [y] at d
  by_contra ne
  have idx : ∀ i j : Fin 4, input i = input j → eight i 3 = eight j 3 → i = j := by decide
  have n : held p ≠ held q :=
    fun h => ne (idx p q (congrArg Prod.fst h) (congrArg (fun t : Stage => t.2 3) h))
  exact cannotStop v false (0,0) (by rw [a,d]; exact ⟨n,apart p,apart q⟩)
    (by rw [a]; exact rests p) (by rw [d]; exact rests q)

end Seeker.Raw285
