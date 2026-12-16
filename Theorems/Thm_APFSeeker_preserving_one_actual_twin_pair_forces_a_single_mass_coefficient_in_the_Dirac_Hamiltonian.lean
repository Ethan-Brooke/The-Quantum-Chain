/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_preserving_one_actual_twin_pair_forces_a_single_mass_coefficient_in_the_Dirac_Hamiltonian
title: One nonzero twin comparison fixes the relative scalar of the entire generator
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: One nonzero twin comparison fixes the relative scalar of the entire generator. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_single_paid_history_reads_the_two_twin_columns_and_their_common_reverse_quarter_turn
import Theorems.Thm_APFSeeker_the_only_rest_terms_with_even_square_exchange_the_two_hands_by_scalar_amounts

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem sameExchange (d : ℂ) : d • betaM = blockMix (-d) (-d) := by
  simp [betaM,blockMix,fromBlocks_smul]

theorem betaTwin (v : Spinor) : betaM *ᵥ twin v = twin v := by
  have h := action (-1) (-1) v
  rw [← sameExchange,one_smul] at h
  simpa [twin] using h

theorem atOneTwin (v : Spinor) (nz : v 0 ≠ 0) (M : M4) :
    AxisEven M ∧ OnTwin (M *ᵥ twin v) ↔ ∃ d : ℂ, M = d • betaM := by
  constructor
  · rintro ⟨e,p⟩
    obtain ⟨b,c,rfl⟩ := onlyMix M e
    rw [action] at p
    have z := p 0
    have u : c = b := by
      apply mul_right_cancel₀ nz
      simpa [split] using z
    subst c
    exact ⟨-b,by rw [sameExchange,neg_neg]⟩
  · rintro ⟨d,rfl⟩
    refine ⟨(exactMix _).mpr ⟨-d,-d,sameExchange d⟩,?_⟩
    rw [Matrix.smul_mulVec,betaTwin]
    intro j
    simp [twin,split]

theorem realCoefficient (d : ℂ) (h : (d • betaM)ᴴ = d • betaM) :
    ∃ t : ℝ, d = (t : ℂ) := by
  have r := congrArg (fun M : M4 => M (.inl 0) (.inr 0)) h
  have e : conj d = d := by simpa [betaM,Matrix.conjTranspose_apply] using r
  exact ⟨d.re,(Complex.conj_eq_iff_re.mp e).symm⟩

theorem actualForm {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord}
    {s : Room} {a : Pair} (h : served C hr b w s a)
    (M : M4) (sa : Mᴴ = M) (e : AxisEven M) (p : OnTwin (M *ᵥ cuts s)) :
    ∃ t : ℝ, M = (t : ℂ) • betaM ∧ ∀ k : ℝ × ℝ × ℝ,
      alphaM (kDotG k) + M = diracH t k := by
  rw [link h] at p
  obtain ⟨d,rfl⟩ := (atOneTwin _ (firstNonzero s) M).mp ⟨e,p⟩
  obtain ⟨t,rfl⟩ := realCoefficient d sa
  refine ⟨t,rfl,?_⟩
  intro k
  simp [alphaM,diracH,betaM,fromBlocks_smul,fromBlocks_add]

end Seeker.Mass206
