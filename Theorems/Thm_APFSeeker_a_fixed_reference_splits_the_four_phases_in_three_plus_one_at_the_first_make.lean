/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_a_fixed_reference_splits_the_four_phases_in_three_plus_one_at_the_first_make
title: A fixed reference splits the four phases in three plus one at the first make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: A fixed reference splits the four phases in three plus one at the first make. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerRelativeSignWiresAndTwoQuestionsAtTheReceiver

set_option autoImplicit false

namespace Seeker.Reference292

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)

theorem distinct (i j : Fin 4) (r : (number (i,0)).r = (number (j,0)).r)
    (x : (number (i,0)).x = (number (j,0)).x) : i = j := by
  revert i j
  decide +kernel

theorem reference (x y : ℤ) (s : Bool) :
    broad (fun i => SideOpen s (withRef x y i)) ∧
    broad (fun i => SideOpen s (relay (withRef x y i))) ∧
    broad (fun i => SideOpen s (relay (relay (withRef x y i)))) := by
  refine ⟨?_,?_,?_⟩
  · cases s
    · change broad (fun _ => x ≠ 0 ∨ y ≠ 0)
      by_cases p : x ≠ 0 ∨ y ≠ 0
      · exact Or.inr (fun _ _ _ => Or.inl p)
      · exact Or.inl (fun _ => p)
    · right
      intro i j ne
      by_contra p
      simp only [SideOpen,withRef] at p
      exact ne (distinct i j (by omega) (by omega))
  · right
    intro i j ne
    by_contra p
    cases s <;> simp only [SideOpen,relay,withRef] at p <;>
      exact ne (distinct i j (by omega) (by omega))
  · right
    intro i j ne
    by_contra p
    cases s <;> simp only [SideOpen,relay,withRef] at p <;>
      exact ne (distinct i j (by omega) (by omega))

theorem allHeadings (u : Fin 4 → NumG)
    (h : ∀ s, broad (fun i => SideOpen s (u i)))
    :
    ∀ s, broad (fun i => SideOpen s (relay (relay (relay (u i))))) := by
  intro s
  simp only [Read221.back, APFTwoG.KFiveReading.a_side_is_open_after_a_nonzero_multiple_exactly_when_before
    2 2 (Or.inl two_ne_zero) s]
  exact h s

end Seeker.Reference292
