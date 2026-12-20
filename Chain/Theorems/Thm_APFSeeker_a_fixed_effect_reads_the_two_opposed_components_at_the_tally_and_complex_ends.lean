/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_a_fixed_effect_reads_the_two_opposed_components_at_the_tally_and_complex_ends
title: The first occupied direction gives a legal fixed effect with the same numerator on both K2 readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: The first occupied direction gives a legal fixed effect with the same numerator on both K2 readings. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_product_enters_the_held_tallies_at_the_first_tick_but_not_before
import Definitions.Def_APFSib_TheTalliesFragmentOnNRingsItsStatesNonzeroGaussianNumbersItsEffectsGaussianMapsReadBetweenNoughtAndTheSizeItsWeightTheRatioReadingAndItsRuns
import Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

open APFSib.K2OnTallies APFSib.TheFarEndOnTallies Matrix
open Seeker.Return228 (kept)

theorem firstEffect : ∃ E : TalEf 2, E.val = Matrix.single 0 0 1 := by
  refine ⟨⟨Matrix.single 0 0 1, ?_, ?_⟩, rfl⟩
  · simp
  intro z
  rw [readZ_single, one_mul, mul_comm, ← Zsqrtd.norm_eq_mul_conj, sizeZ_eq,
    Fin.sum_univ_two]
  simpa using And.intro (GaussianInt.norm_nonneg (z 0))
    (le_add_of_nonneg_right (a := (z 0).norm) (GaussianInt.norm_nonneg (z 1)))

theorem selected (b : Bool) (a : Square) (h : gainPair false (readPair a) = kept b) :
    let x := twoNumbers (a.1.2,a.2.1)
    x = ![if b then ⟨-4,-4⟩ else 0,⟨0,4⟩] := by
  cases b <;> simp only [readPair, view, gainPair, kept, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq, Num4.mk.injEq] at h ⊢
  all_goals
    funext j
    fin_cases j <;> apply Zsqrtd.ext <;> simp [twoNumbers] <;> simp_all

theorem outputs (b : Bool) (x : Fin 2 → GaussianInt)
    (hx : x = ![if b then ⟨-4,-4⟩ else 0,⟨0,4⟩]) :
    x ≠ 0 ∧
    (sizeZ x = if b then 48 else 16) ∧
    (readZ x (Matrix.single 0 0 1) = if b then 32 else 0) ∧
    (APFSib.K2Readout.state (toC x) (Matrix.single 0 0 1) = if b then 32 else 0) ∧
    (readQ x (Matrix.single 0 0 1) = if b then 2 / 3 else 0) := by
  have s : sizeZ x = if b then 48 else 16 := by
    rw [hx,sizeZ_eq,Fin.sum_univ_two]
    cases b <;> decide
  have e : readZ x (Matrix.single 0 0 1) = if b then 32 else 0 := by
    rw [hx,readZ_single]
    cases b <;> decide
  refine ⟨?_,s,e,?_,?_⟩
  · intro t
    rw [(sizeZ_eq_zero x).mpr t] at s
    cases b <;> contradiction
  · rw [APFSib.K2Readout.state_single,one_mul,hx]
    cases b <;> norm_num [toC, Complex.mul_re]
  · rw [readQ,e,s]
    cases b <;> norm_num

end Seeker.Held230
