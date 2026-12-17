/-
APF Foundation Ledger — private research, Seeker 221
name: APFSeeker_a_positive_trace_account_cannot_carry_the_signed_number_linearly
title: A direct signed carrying of the number cannot have nonzero trace under the K5 knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 v2.31 and Supplement v7.33, rows 1588, 1660, 2273 and 2277, Builder 484.
statement: A direct signed carrying of the number cannot have nonzero trace under the K5 knock. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourSideWeightsOnAnOriginalTwoGaussianNumber
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Seeker.Read221

open APFTwoG APFOne.Choi APFSib.KFiveTarget Matrix Complex
open APFSib.Place (relayM sideM)
open APFTwoG.Place (cpart)
open APFTwoG.MarkWorld (relay partOn)

/-- Only the positive trace scale and two knocks are used. Even an
arbitrary encoding that carries reversal as negation loses all trace. -/
theorem oddTrace {Ms : Set Op} {out : Bool → Op} (k : K5Target Ms out)
    {Φ : Op} (mem : Φ ∈ Ms) (J : NumG → M)
    (knock : ∀ q, Φ (J q) = J (turns q))
    (rev : ∀ q, J (turns (turns q)) = -J q) (q : NumG) :
    trace (J q) = 0 := by
  obtain ⟨c,hc,scale⟩ := k.2.2.2.2 Φ mem
  have e : trace (J (turns (turns q))) = (c : ℂ) * (c * trace (J q)) := by
    rw [← knock, ← knock, scale, scale]
  rw [rev, trace_neg] at e
  have pos : 0 < c * c + 1 := by nlinarith
  have nz : (c : ℂ) * c + 1 ≠ 0 := by exact_mod_cast (ne_of_gt pos)
  apply (mul_eq_zero.mp (show ((c : ℂ) * c + 1) * trace (J q) = 0 by
    rw [add_mul, one_mul, mul_assoc, ← e, neg_add_cancel])).resolve_left nz

/-- Column action would act directly on each raw vector column.
The quarter turn makes the trace of the identity imaginary. -/
theorem noColumn {Ms : Set Op} {out : Bool → Op} (k : K5Target Ms out) :
    ¬ ∃ Φ ∈ Ms, ∀ X : M, Φ X = I • X := by
  rintro ⟨Φ,hΦ,h⟩
  obtain ⟨c,_,scale⟩ := k.2.2.2.2 Φ hΦ
  have e := congrArg Complex.im (scale 1)
  rw [h, trace_smul] at e
  norm_num [Matrix.trace, Fin.sum_univ_two] at e

/-- A linear map on complex vectors carries reversal as negation. -/
theorem signedLinear {Ms : Set Op} {out : Bool → Op} (k : K5Target Ms out)
    {Φ : Op} (mem : Φ ∈ Ms) (J : (Fin 2 → ℂ) →ₗ[ℂ] M)
    (knock : ∀ q, Φ (J (cpart q)) = J (cpart (turns q))) (q : NumG) :
    trace (J (cpart q)) = 0 := by
  refine oddTrace k mem (fun u => J (cpart u)) knock ?_ q
  intro u
  have e : cpart (turns (turns u)) = -cpart u := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [turns,cpart]
  rw [e, map_neg]

end Seeker.Read221
