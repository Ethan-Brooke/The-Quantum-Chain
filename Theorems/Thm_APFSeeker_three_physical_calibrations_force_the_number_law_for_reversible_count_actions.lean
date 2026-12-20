/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_three_physical_calibrations_force_the_number_law_for_reversible_count_actions
title: On the original receiver three calibrations force number descent for additive actions preserving counts both ways
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: On the original receiver three calibrations force number descent for additive actions preserving counts both ways. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_all_calibrated_way_permutations_pass_the_step_law_on_arbitrary_signed_tallies
import Theorems.Thm_APFSeeker_the_original_prepared_service_and_all_positive_separations_retain_the_whole_three_key_budget
import Theorems.Thm_APFSeeker_all_sixteen_presentations_have_their_paired_tests_precisely_when_three_agree
import Theorems.Thm_APFSeeker_agreement_on_every_reached_tally_does_not_control_an_unvisited_way
import Theorems.Thm_APFSeeker_a_reversible_additive_action_preserving_counts_both_ways_is_a_permutation_of_ways

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open APFOriented
open APFBuilder.CallSevenFromSteps

/-- A proposed observation is tested only at three reached finishes.
The output is the actual sum up to a Gaussian unit. A common reading
of the receiver must agree there. No equation on arbitrary balanced
tallies or relation between the two output places is a premise. -/
theorem calibration (L : (W → ℤ) ≃+ (W → ℤ)) (pos : ∀ t, 0 ≤ L t ↔ 0 ≤ t)
    (read : Room → Chart)
    (correct : ∀ y ∈ [east,north,west],
      read (flatFinish (packed97 north y)) = JtSum [numN (L (tally north y))]) :
    (∃ p : Move, (∀ t, L t = push p t) ∧ stays p ∧ twins p) ∧
    (∀ t u, numN t = numN u → numN (L t) = numN (L u)) := by
  obtain ⟨p,hp⟩ := permutation L pos
  have check (y) (mem : y ∈ [east,north,west]) :
      read (flatFinish (packed97 north y)) = probe p y := by
    have e := correct y mem
    rw [hp] at e
    exact e
  have a := check east (by simp)
  have b := check north (by simp)
  have c := check west (by simp)
  have h : three p := ⟨a.symm.trans b, b.symm.trans c⟩
  refine ⟨⟨p,hp,(places p h).1,necessity p h⟩,fun t u eq => ?_⟩
  rw [hp,hp]
  exact through p h t u eq

theorem run {S κ : Type*} (L : S → ((W → ℤ) ≃+ (W → ℤ)))
    (pos : ∀ s t, 0 ≤ L s t ↔ 0 ≤ t) (read : S → Room → Chart)
    (correct : ∀ s y, y ∈ [east,north,west] →
      read s (flatFinish (packed97 north y)) = JtSum [numN (L s (tally north y))])
    (ρ : κ → (W → ℤ) → Bool) (om : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (F G : FamilyN 2) :
    let act := fun s t => L s t
    (tallyN F = tallyN G →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN G)) = true) ∧
      (omult oppN (tallyN F) = omult oppN (tallyN G) →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN G)) = true) :=
  where_every_step_acts_through_the_number_the_family_ends_hold_with_no_call_7
    (fun s t => L s t) (fun s => (calibration _ (pos s) _ (correct s)).2) ρ om F G

theorem operational (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) (p : Move) :
    (observable C b m p ↔ three p) ∧
    (observable C b m p →
      stays p ∧ twins p ∧ (∀ t u, numN t = numN u → numN (push p t) = numN (push p u))) ∧
    ¬ observable C b m flip := by
  have ok := distinguish C hc hr b m p
  exact ⟨ok,fun h => ⟨(places p (ok.mp h)).1, necessity p (ok.mp h),
    through p (ok.mp h)⟩,(excludes C hc hr b m).2.2.1⟩

end Seeker.Joint306
