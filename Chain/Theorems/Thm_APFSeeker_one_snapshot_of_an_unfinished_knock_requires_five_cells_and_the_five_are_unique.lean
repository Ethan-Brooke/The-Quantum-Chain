/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_one_snapshot_of_an_unfinished_knock_requires_five_cells_and_the_five_are_unique
title: A snapshot separating all moving cuts from all rests needs five source cells and has one minimum choice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A snapshot separating all moving cuts from all rests needs five source cells and has one minimum choice. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_outputs_still_show_the_old_phase_at_the_first_update_of_every_turn

set_option autoImplicit false

namespace Seeker.Raw287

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
open Seeker.Response284 Seeker.Raw286

/-- Coordinate 0 is the drive. Gate j occupies coordinate j+1. -/
theorem necessary (u : Fin 9 → Bool) (h : separates u) :
    u 2 = true ∧ u 6 = true ∧ u 7 = true ∧ u 8 = true ∧
    (u 0 = true ∨ (u 1 = true ∧ u 5 = true)) := by
  have h2 : u 2 = true := by
    by_contra a
    apply h 1 2 2 (by decide)
    refine ⟨fun _ => rfl,?_⟩
    intro i v
    fin_cases i <;> first | rfl | exact False.elim (a v)
  have h6 : u 6 = true := by
    by_contra a
    apply h 3 0 2 (by decide)
    refine ⟨fun _ => rfl,?_⟩
    intro i v
    fin_cases i <;> first | rfl | exact False.elim (a v)
  have h7 : u 7 = true := by
    by_contra a
    apply h 2 3 2 (by decide)
    refine ⟨fun _ => rfl,?_⟩
    intro i v
    fin_cases i <;> first | rfl | exact False.elim (a v)
  have h8 : u 8 = true := by
    by_contra a
    apply h 0 1 2 (by decide)
    refine ⟨fun _ => rfl,?_⟩
    intro i v
    fin_cases i <;> first | rfl | exact False.elim (a v)
  refine ⟨h2,h6,h7,h8,?_⟩
  by_cases no : u 0 = true
  · exact Or.inl no
  · right
    have h1 : u 1 = true := by
      by_contra a
      apply h 0 0 0 (by decide)
      refine ⟨fun v => False.elim (no v),?_⟩
      intro i v
      fin_cases i <;> first | rfl | exact False.elim (a v)
    have h5 : u 5 = true := by
      by_contra a
      apply h 1 1 0 (by decide)
      refine ⟨fun v => False.elim (no v),?_⟩
      intro i v
      fin_cases i <;> first | rfl | exact False.elim (a v)
    exact ⟨h1,h5⟩

theorem sufficient (u : Fin 9 → Bool) (a : u 0 = true) (b : u 2 = true)
    (c : u 6 = true) (d : u 7 = true) (e : u 8 = true) : separates u := by
  intro p q k h z
  have eq : busy (sample p k) = busy (held q) := by
    unfold busy
    rw [z.1 a,z.2 1 b,z.2 5 c,z.2 6 d,z.2 7 e]
  rw [(detects p k).1,(detects q k).2,decide_eq_true h] at eq
  exact Bool.false_ne_true eq.symm

theorem minimum (u : Fin 9 → Bool) (h : separates u) :
    let S := Finset.univ.filter (fun i => u i = true)
    S = {0,2,6,7,8} ∨ 6 ≤ S.card := by
  let A : Finset (Fin 9) := {0,2,6,7,8}
  let B : Finset (Fin 9) := {1,2,5,6,7,8}
  let S := Finset.univ.filter (fun i => u i = true)
  obtain ⟨h2,h6,h7,h8,x | ⟨y,z⟩⟩ := necessary u h
  · have sub : A ⊆ S := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
    by_cases he : S = A
    · exact Or.inl he
    · have lt := Finset.card_lt_card (show A ⊂ S from ⟨sub,fun i => he (Finset.Subset.antisymm i sub)⟩)
      rw [show A.card = 5 by decide] at lt
      exact Or.inr lt
  · have sub : B ⊆ S := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have le := Finset.card_le_card sub
    rw [show B.card = 6 by decide] at le
    exact Or.inr le

end Seeker.Raw287
