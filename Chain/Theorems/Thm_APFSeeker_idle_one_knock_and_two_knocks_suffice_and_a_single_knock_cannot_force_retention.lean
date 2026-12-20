/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_idle_one_knock_and_two_knocks_suffice_and_a_single_knock_cannot_force_retention
title: Three short histories suffice and the repeated turn rules out a concrete resetting response
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Three short histories suffice and the repeated turn rules out a concrete resetting response. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_four_short_controls_characterize_the_whole_one_bit_observation_law

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

theorem finalStage (p : Fin 4) : sample p 3 = held (p+1) := by
  have h : ∀ i : Fin 4, (sample i 3).1 = (held (i+1)).1 ∧
      ∀ g, (sample i 3).2 g = (held (i+1)).2 g := by decide +kernel
  exact Prod.ext (h p).1 (funext (h p).2)

theorem afterTurn (f : Rule) (p : Fin 4)
    (silence : readAt f (held (p+1)) false = false)
    (hit : cycleRead f p false = true) :
    readAt f (held (p+1)) (cycleRead f p false) = true := by
  rw [hit]
  unfold cycleRead at hit
  rw [finalStage] at hit
  generalize readAt f (sample p 2) _ = last at hit
  cases last
  · exact False.elim (Bool.false_ne_true (silence.symm.trans hit))
  · exact hit

theorem threeChecks (f : Rule) :
    (∀ p : Fin 4, readAt f (held p) false = false ∧ cycleRead f p false = true ∧
      cycleRead f (p+1) (cycleRead f p false) = true) ↔ f = detect := by
  rw [← uniqueRule]
  constructor
  · intro h p
    exact ⟨(h p).1,(h p).2.1,afterTurn f p (h (p+1)).1 (h p).2.1,(h p).2.2⟩
  · exact fun h p => ⟨(h p).1,(h p).2.1,(h p).2.2.2⟩

theorem secondNeeded :
    ∃ f : Rule, (∀ p : Fin 4,
      readAt f (held p) false = false ∧ cycleRead f p false = true ∧
      readAt f (held (p+1)) (cycleRead f p false) = true) ∧
      cycleRead f 1 (cycleRead f 0 false) = false := by
  refine ⟨fun a x y b => if !a && x && y then !b else detect a x y b,?_⟩
  decide +kernel

theorem silentNeeded :
    ∃ f : Rule, (∀ p : Fin 4, cycleRead f p false = true ∧
      cycleRead f (p+1) (cycleRead f p false) = true) ∧ readAt f (held 0) false = true :=
  ⟨fun _ _ _ _ => true,fun _ => ⟨rfl,rfl⟩,rfl⟩

theorem singleNeeded :
    ∃ f : Rule, (∀ p : Fin 4, readAt f (held p) false = false ∧
      cycleRead f (p+1) (cycleRead f p false) = true) ∧
      cycleRead f 1 false = false := by
  refine ⟨fun a x y b => if !a && x && y then b else detect a x y b,?_⟩
  decide +kernel

end Seeker.Raw288
