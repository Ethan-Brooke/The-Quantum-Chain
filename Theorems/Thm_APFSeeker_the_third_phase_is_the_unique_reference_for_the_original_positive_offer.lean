/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_third_phase_is_the_unique_reference_for_the_original_positive_offer
title: The third phase is the unique reference for the original positive offer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The third phase is the unique reference for the original positive offer. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_way_observes_the_two_relative_supports_on_alternative_words
import Theorems.Thm_APFSeeker_every_one_way_word_passes_none_three_or_four_of_the_fixed_reference_phases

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

theorem onlyThree (j : Fin 4) :
    (∀ i : Fin 4, (firstB (i,j) = true ∧ secondB (i,j) = true) ↔ opens (i,j)) ↔ j = 3 := by
  unfold opens
  revert j
  decide +kernel

theorem uniqueReference (j : Fin 4) (rec : Rc → Bool) (k : Fin 3) :
    (∀ i : Fin 4, (accepts rec k true (number (i,j)) ∧
        APFTwoG.MarkWorld.InClass k (rec,number (i,j)) (secondQ k)) ↔ opens (i,j)) ↔ j = 3 := by
  rw [← onlyThree]
  apply forall_congr'
  intro i
  rw [actualQuestion,twoOpen,(supports _).1,(supports _).2]

theorem eachNeeded :
    (firstB (3,3) = true ∧ ¬ opens (3,3)) ∧
    (secondB (2,3) = true ∧ ¬ opens (2,3)) := by
  unfold opens
  decide +kernel

theorem noSingleAtThree (rec : Rc → Bool) (k : Fin 3) (p : WordFrom APFTwoG.MarkWorld.Fr k) :
    ¬ ∀ i, APFTwoG.MarkWorld.InClass k (rec,number (i,3)) p ↔ opens (i,3) := by
  exact noSingleWord 1 1 rec k p

theorem partnerMatters :
    (firstB (0,3) = true ∧ secondB (0,3) = true) ∧
    (firstB (0,1) = false ∧ secondB (0,1) = true) ∧
    (firstB (0,0) = true ∧ secondB (0,0) = false) := by
  decide +kernel

end Seeker.Reference292
