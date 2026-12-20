/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_two_questions_determine_the_unique_gaussian_reference_from_the_receiver_test
title: The two questions determine the unique gaussian reference from the receiver test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The two questions determine the unique gaussian reference from the receiver test. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_third_phase_is_the_unique_reference_for_the_original_positive_offer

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

/-- Only the two blocked phases are needed for necessity. Both tests have
    to be evaluated on the same supplied heading pair before any make. -/
theorem twoBlocks (x y : ℤ)
    (p : ¬ (SideOpen true (relay (withRef x y 2)) ∧
      SideOpen false (relay (relay (withRef x y 2)))))
    (q : ¬ (SideOpen true (relay (withRef x y 3)) ∧
      SideOpen false (relay (relay (withRef x y 3))))) :
    x = 1 ∧ y = 1 := by
  change ¬ ((1-y ≠ 0 ∨ -1+x ≠ 0) ∧
    (1-y+(-1-x) ≠ 0 ∨ -1+x-(1+y) ≠ 0)) at p
  change ¬ ((1-y ≠ 0 ∨ 1+x ≠ 0) ∧
    (1-y+(1-x) ≠ 0 ∨ 1+x-(1+y) ≠ 0)) at q
  omega

theorem forcedReference (x y : ℤ) (rec : Rc → Bool) (k : Fin 3) :
    (∀ i, (accepts rec k true (withRef x y i) ∧
      APFTwoG.MarkWorld.InClass k (rec,withRef x y i) (secondQ k)) ↔ opens (i,3)) ↔
      x = 1 ∧ y = 1 := by
  constructor
  · intro fit
    simp only [actualQuestion,twoOpen] at fit
    exact twoBlocks x y (fun p => Bool.false_ne_true ((fit 2).mp p))
      (fun q => Bool.false_ne_true ((fit 3).mp q))
  · rintro ⟨rfl,rfl⟩
    exact (uniqueReference 3 rec k).mpr rfl

end Seeker.Reference292
