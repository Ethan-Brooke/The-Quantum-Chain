/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_a_reversible_additive_action_preserving_counts_both_ways_is_a_permutation_of_ways
title: An additive equivalence that preserves nonnegative integer tallies in both directions permutes individual ways
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: An additive equivalence that preserves nonnegative integer tallies in both directions permutes individual ways. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver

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

private theorem point (i : W) (v : W → ℤ) (pos : 0 ≤ v) (nz : v ≠ 0)
    (small : v ≤ Pi.single i 1) : v = Pi.single i 1 := by
  have away (j : W) (h : j ≠ i) : v j = 0 := by
    have t := small j
    rw [Pi.single_eq_of_ne h] at t
    exact le_antisymm t (pos j)
  have atI : v i ≠ 0 := by
    intro h
    apply nz
    funext j
    by_cases e : j = i
    · exact e.symm ▸ h
    · exact away j e
  funext j
  by_cases h : j = i
  · subst j
    have t := small i
    have q : 0 ≤ v i := pos i
    rw [Pi.single_eq_same] at t ⊢
    change v i ≤ (1 : ℤ) at t
    change v i = (1 : ℤ)
    omega
  · rw [away j h,Pi.single_eq_of_ne h]

theorem permutation (L : (W → ℤ) ≃+ (W → ℤ))
    (pos : ∀ v, 0 ≤ L v ↔ 0 ≤ v) : ∃ p : Move, ∀ v, L v = push p v := by
  let δ : W → W → ℤ := fun i => Pi.single i 1
  have lo (i : W) : 0 ≤ δ i := by
    intro j
    simp only [δ,Pi.single_apply,Pi.zero_apply]
    split <;> norm_num
  have nz (i : W) : δ i ≠ 0 := by
    intro e
    have q := congrFun e i
    simp [δ] at q
  have inj : Function.Injective δ := by
    intro i j h
    by_contra ne
    have e := congrFun h i
    simp [δ,Pi.single_eq_of_ne ne] at e
  have mono (u v : W → ℤ) : L u ≤ L v ↔ u ≤ v := by
    rw [← sub_nonneg,← map_sub,pos,sub_nonneg]
  have each (i : W) : ∃ j, L (δ i) = δ j := by
    have n : L (δ i) ≠ 0 := fun e => nz i (L.injective (e.trans L.map_zero.symm))
    have h : 0 ≤ L (δ i) := (pos _).mpr (lo _)
    obtain ⟨j,d⟩ : ∃ j, L (δ i) j ≠ 0 := by
      by_contra! no
      exact n (funext no)
    have le : δ j ≤ L (δ i) := by
      intro k
      by_cases eq : k = j
      · subst k
        have low : 0 ≤ L (δ i) j := h j
        have one : δ j j = (1 : ℤ) := Pi.single_eq_same _ _
        rw [one]
        change (1 : ℤ) ≤ L (δ i) j
        omega
      · simpa only [δ,Pi.single_eq_of_ne eq] using (show (0 : ℤ) ≤ L (δ i) k from h k)
    obtain ⟨v,e⟩ := L.surjective (δ j)
    rw [← e] at le
    have vpos := (pos v).mp (e.symm ▸ lo j)
    have vn : v ≠ 0 := fun eq => nz j (e.symm.trans (eq ▸ L.map_zero))
    have q : v = δ i := point i v vpos vn ((mono _ _).mp le)
    exact ⟨j,(congrArg L q.symm).trans e⟩
  choose f hf using each
  have ji : Function.Injective f := fun i j e =>
    inj (L.injective ((hf i).trans ((congrArg δ e).trans (hf j).symm)))
  let p : Move := Equiv.ofBijective f ⟨ji,Finite.surjective_of_injective ji⟩
  have df (i : W) : L (δ i) = δ (p i) := hf i
  refine ⟨p,fun v => ?_⟩
  have expansion : (∑ i, v i • δ i) = v := by
    funext j
    simp [Finset.sum_apply,δ,Pi.single_apply]
  calc
    L v = L (∑ i, v i • δ i) := congrArg L expansion.symm
    _ = push p v := by
      rw [map_sum]
      simp only [map_zsmul,df]
      funext j
      have atJ (i : W) : j = p i ↔ p.symm j = i := p.symm_apply_eq.symm
      simp [Finset.sum_apply,δ,Pi.single_apply,push,atJ]

end Seeker.Joint306
