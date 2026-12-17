/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_every_angle_passes_the_eight_checks_and_preserves_the_actual_twin_at_rest
title: Every angle satisfies the tests so the exchange form leaves the value free
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Every angle satisfies the tests so the exchange form leaves the value free. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_full_task_and_bill_support_the_twin_test_and_separate_both_mass_obligations
import Theorems.Thm_APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared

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

theorem allAngles (θ : ℝ) (k : Mom) :
    Fits (offer (Real.cos θ) ((Real.sin θ : ℂ) • betaM) (free k)) := by
  rw [identify _ _ θ rfl rfl]
  have h := at_every_real_momentum_and_mass_angle_the_Dirac_round_is_unitary θ k 1
  rw [Complex.ofReal_one] at h
  exact h.1

theorem noSelection {C : NNReal} {hr : Respects C} {b : Bool}
    {w : LocalWord} {s : Room} {a : Pair} (h : served C hr b w s a) (θ : ℝ) :
    EightChecks (Real.cos θ) ((Real.sin θ : ℂ) • betaM) ∧
    OnTwin (offer (Real.cos θ) ((Real.sin θ : ℂ) • betaM) (free (0,0,0)) *ᵥ cuts s) := by
  refine ⟨⟨allAngles θ _,allAngles θ _,fun _ _ => ⟨allAngles θ _,allAngles θ _⟩⟩,?_⟩
  rw [identify _ _ θ rfl rfl,link h]
  have u := restAction (asSpinor (reading s)) θ 1
  rw [Complex.ofReal_one] at u
  rw [u]
  intro j
  simp [twin,split]

theorem classification {C : NNReal} {hr : Respects C} {b : Bool}
    {w : LocalWord} {s : Room} {a : Pair} (h : served C hr b w s a)
    (c : ℝ) (nz : c ≠ 0) (M : M4) :
    EightChecks c M ∧ OnTwin (offer c M (free (0,0,0)) *ᵥ cuts s) ↔
    ∃ θ : ℝ, Real.cos θ = c ∧ M = (Real.sin θ : ℂ) • betaM ∧
      ∀ k : Mom, offer c M (free k) = diracRound θ k 1 := by
  refine ⟨fun e => uniqueShape h c nz M e.1 e.2,?_⟩
  rintro ⟨θ,rfl,rfl,_⟩
  exact noSelection h θ

end Seeker.Mass206
