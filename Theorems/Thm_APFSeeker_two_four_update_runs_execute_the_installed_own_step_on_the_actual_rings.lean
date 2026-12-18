/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_two_four_update_runs_execute_the_installed_own_step_on_the_actual_rings
title: The native updates realize the installed own step on both actual rings for every drawn owner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The native updates realize the installed own step on both actual rings for every drawn owner. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_each_listed_cell_sets_only_its_input_and_the_wire_keeps_no_place_address

set_option autoImplicit false

namespace Seeker.Setting282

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem active (k : Fin 2) (s : Room) (n : ℕ) :
    context89 ((act (tick k))^[n] s).2 k =
      ((context89 s.2 k).1,settle eightStep (context89 s.2 k).1 n (context89 s.2 k).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Split150.tickReading,ih]
    rfl

theorem other (k j : Fin 2) (e : j ≠ k) (s : Room) (n : ℕ) :
    context89 ((act (tick k))^[n] s).2 j = context89 s.2 j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Profile186.other _ k j e).trans ih

theorem burstRuns (k : Fin 2) (s : Room) (n : ℕ) :
    Executes step (burst k n) s ((act (tick k))^[n] s) ∧
    charge (burst k n) = ∅ ∧ ((act (tick k))^[n] s).1 = s.1 ∧
    ((act (tick k))^[n] s).2.1 = s.2.1 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [burst,Function.iterate_succ_apply']
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,_,⟨trivial,rfl⟩,rfl⟩,?_,?_,?_⟩
    · rw [charge_append,ih.2.1,Finset.empty_union]
      change keptFrag _ _ _ (tick k) ∪ ∅ = ∅
      rw [Split150.keptTick,Finset.empty_union]
    · exact ih.2.2.1
    · refine Eq.trans ?_ ih.2.2.2
      funext i
      fin_cases k <;> fin_cases i <;> rfl

theorem execute (a : Setting) (s : Room) :
    Executes step (word a) s (endRoom a s) ∧ charge (word a) = ∅ ∧
    (endRoom a s).1 = s.1 ∧ (endRoom a s).2.1 = s.2.1 := by
  obtain ⟨r,f,g,l⟩ := burstRuns 0 (setRoom a s) 4
  obtain ⟨u,h,j,k⟩ := burstRuns 1 (settleRoom 0 (setRoom a s)) 4
  rw [word,executes_append,charge_append,charge_append,free,f,h,Finset.empty_union,Finset.empty_union]
  exact ⟨⟨_,(executes_append step _ _ _ _).mpr ⟨_,setRuns a s,r⟩,u⟩,rfl,j.trans g,
    k.trans (l.trans (listed a s))⟩

theorem exactAction (a : Setting) (s : Room) (lit : ∀ i, value (s.2.1 i) = true) :
    context89 (endRoom a s).2 = ownStepCtx a (context89 s.2) := by
  funext i
  rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl
  · unfold endRoom settleRoom
    rw [other 1 0 (by decide),active,setReading a s lit]
    rfl
  · unfold endRoom settleRoom
    rw [active,other 0 1 (by decide),setReading a s lit]
    rfl

end Seeker.Setting282
