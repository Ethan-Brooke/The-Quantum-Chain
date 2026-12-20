/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_all_calibrated_way_permutations_pass_the_step_law_on_arbitrary_signed_tallies
title: The paid three-test constraint supplies Builder row 2279 for arbitrary runs of calibrated way permutations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: The paid three-test constraint supplies Builder row 2279 for arbitrary runs of calibrated way permutations. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_any_way_permutation_compatible_with_the_three_joint_readings_preserves_both_opposites
import Theorems.Thm_APFSeeker_no_paid_future_separates_three_original_trials_for_the_way_test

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

theorem through (p : Move) (h : three p) (t u : W → ℤ)
    (e : numN t = numN u) : numN (push p t) = numN (push p u) := by
  apply (Fiber220.neutralIff (push p) (fun _ _ => rfl)).mpr _ t u e
  intro v z w
  have k : p.symm (oppN w) = oppN (p.symm w) := by
    apply p.injective
    rw [p.apply_symm_apply,necessity p h,p.apply_symm_apply]
  exact (z (p.symm w)).trans (congrArg v k.symm)

theorem ends {S κ : Type*} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) (p : S → Move) (ok : ∀ s, observable C b m (p s))
    (ρ : κ → (W → ℤ) → Bool) (om : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (F G : FamilyN 2) :
    let act := fun s => push (p s)
    (tallyN F = tallyN G →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN G)) = true) ∧
      (omult oppN (tallyN F) = omult oppN (tallyN G) →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN G)) = true) :=
  where_every_step_acts_through_the_number_the_family_ends_hold_with_no_call_7
    (fun s => push (p s))
    (fun s => through _ (fixedAnswer C hc hr b m _ (ok s))) ρ om F G

theorem excludes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) :
    (∀ t, push flip t = Fiber220.action t) ∧
    ¬ three flip ∧ ¬ observable C b m flip ∧
    ¬ ∃ read : Room → Chart, ∀ y, read (flatFinish (packed97 north y)) = probe flip y := by
  have no : ¬ three flip := fun h => Fiber220.splits
    (through flip h _ _ Fiber220.oneNumber)
  exact ⟨fun _ => rfl,no,fun h => no (fixedAnswer C hc hr b m flip h),
    fun ⟨r,e⟩ => no (fromRoom flip r e)⟩

end Seeker.Joint306
