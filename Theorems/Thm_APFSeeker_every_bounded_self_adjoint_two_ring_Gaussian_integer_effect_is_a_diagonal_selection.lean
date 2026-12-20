/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_every_bounded_self_adjoint_two_ring_Gaussian_integer_effect_is_a_diagonal_selection
title: Every two-ring effect in the integer tally fragment selects coordinates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Every two-ring effect in the integer tally fragment selects coordinates. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTalliesFragmentOnNRingsItsStatesNonzeroGaussianNumbersItsEffectsGaussianMapsReadBetweenNoughtAndTheSizeItsWeightTheRatioReadingAndItsRuns

set_option autoImplicit false

namespace Seeker.Prediction312
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix

/-- Bounds on four interference vectors leave no nonzero Gaussian integer off the diagonal. -/
theorem selection (e : TalEf 2) :
    e.val 0 1 = 0 ∧ e.val 1 0 = 0 ∧ ∀ j, e.val j j = 0 ∨ e.val j j = 1 := by
  have h := e.property.2
  have c := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M 0 1) e.property.1
  change star (e.val 1 0) = e.val 0 1 at c
  have d : e.val 1 0 = star (e.val 0 1) := by rw [← c,star_star]
  have p := h ![1,1]
  have m := h ![1,-1]
  have i := h ![1,⟨0,1⟩]
  have l := h ![1,⟨0,-1⟩]
  simp [sizeZ, readZ, scoreZ, mulVec, dotProduct, Fin.sum_univ_two,d] at p m i l
  have b : e.val 0 1 = 0 := by
    ext
    · change (e.val 0 1).re = 0
      omega
    · change (e.val 0 1).im = 0
      omega
  refine ⟨b,by rw [d,b,star_zero],?_⟩
  intro j
  have g := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M j j) e.property.1
  change star (e.val j j) = e.val j j at g
  have gi := congrArg Zsqrtd.im g
  rw [Zsqrtd.im_star] at gi
  have im : (e.val j j).im = 0 := by omega
  have same : (e.val j j).re = 0 ∨ (e.val j j).re = 1 := by
    have v := h ![1,0]
    have u := h ![0,1]
    simp [sizeZ, readZ, scoreZ, mulVec, dotProduct, Fin.sum_univ_two] at v u
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega
  rcases same with z|z
  · left
    ext
    · exact z
    · exact im
  · right
    ext
    · exact z
    · exact im

theorem commuting (e f : TalEf 2) : e.val * f.val = f.val * e.val := by
  obtain ⟨a,b,_⟩ := selection e
  obtain ⟨c,d,_⟩ := selection f
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,a,b,c,d,mul_comm]

end Seeker.Prediction312
