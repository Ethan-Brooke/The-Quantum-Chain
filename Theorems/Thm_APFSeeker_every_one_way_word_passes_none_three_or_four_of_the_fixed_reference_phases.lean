/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_every_one_way_word_passes_none_three_or_four_of_the_fixed_reference_phases
title: Every one way word passes none three or four of the fixed reference phases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: Every one way word passes none three or four of the fixed reference phases. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_fixed_reference_splits_the_four_phases_in_three_plus_one_at_the_first_make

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

open APFTwoG.MarkWorld (partOn made)

theorem broadWord {g h : Fin 3} (w : Word APFTwoG.MarkWorld.Fr g h)
    (r : Rc → Bool) (u : Fin 4 → NumG)
    (a : ∀ s, broad (fun i => SideOpen s (u i)))
    (b : ∀ s, broad (fun i => SideOpen s (relay (u i))))
    (c : ∀ s, broad (fun i => SideOpen s (relay (relay (u i))))) :
    broad (fun i => ∃ z, Executes APFTwoG.MarkWorld.step w (r,u i) z) := by
  classical
  induction w generalizing r u with
  | nil => exact Or.inr (fun i _ _ => Or.inl ⟨(r,u i),rfl⟩)
  | @cons g h k f w ih =>
    cases f with
    | rd s =>
      by_cases e : r (g,s) = true
      · simpa only [Read221.tailRuns,APFTwoG.MarkWorld.runs,APFTwoG.MarkWorld.act,
          e,true_and] using ih r u a b c
      · exact Or.inl (fun i t => e ((Read221.tailRuns _ _ _).mp t).1)
    | cross =>
      simpa only [Read221.tailRuns,APFTwoG.MarkWorld.runs,APFTwoG.MarkWorld.act,true_and]
        using ih r (fun i => relay (u i)) b c (allHeadings u a)
    | mk s =>
      by_cases any : ∃ i z, Executes APFTwoG.MarkWorld.step (.cons (.mk g s) w) (r,u i) z
      · obtain ⟨j,t⟩ := any
        obtain ⟨hj,tail⟩ := (Read221.tailRuns _ _ _).mp t
        have yes (i : Fin 4) (hi : SideOpen s (u i)) :
            ∃ z, Executes APFTwoG.MarkWorld.step (.cons (.mk g s) w) (r,u i) z := by
          refine (Read221.tailRuns _ _ _).mpr ⟨hi,?_⟩
          let r' := Function.update r (g,s) true
          exact (Read221.axisRuns w r' s (u i) hi).mpr
            ((Read221.axisRuns w r' s (u j) hj).mp tail)
        rcases a s with none | many
        · exact False.elim (none j hj)
        · exact Or.inr (fun i k ne => (many i k ne).imp (yes i) (yes k))
      · exact Or.inl (fun i z => any ⟨i,z⟩)

theorem emptyOrAtMostOneFailure (x y : ℤ) (rec : Rc → Bool) (k : Fin 3)
    (w : WordFrom APFTwoG.MarkWorld.Fr k) :
    broad (fun i => APFTwoG.MarkWorld.InClass k (rec,withRef x y i) w) := by
  simp only [Read221.paid]
  exact broadWord w.2 rec (withRef x y) (fun s => (reference x y s).1)
    (fun s => (reference x y s).2.1) (fun s => (reference x y s).2.2)

theorem noSingleWord (x y : ℤ) (rec : Rc → Bool) (k : Fin 3)
    (w : WordFrom APFTwoG.MarkWorld.Fr k) :
    ¬ ∀ i, APFTwoG.MarkWorld.InClass k (rec,withRef x y i) w ↔ opens (i,3) := by
  intro fits
  rcases emptyOrAtMostOneFailure x y rec k w with empty | large
  · exact empty 0 ((fits 0).mpr rfl)
  · rcases large 2 3 (by decide) with h | h
    · exact Bool.false_ne_true ((fits 2).mp h)
    · exact Bool.false_ne_true ((fits 3).mp h)

end Seeker.Reference292
