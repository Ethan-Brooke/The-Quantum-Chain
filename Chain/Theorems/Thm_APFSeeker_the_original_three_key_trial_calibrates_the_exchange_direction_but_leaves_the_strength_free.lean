/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_original_three_key_trial_calibrates_the_exchange_direction_but_leaves_the_strength_free
title: Every strength preserves the comparison at rest and the original trial executes both a hold and a reverse quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Every strength preserves the comparison at rest and the original trial executes both a hold and a reverse quarter turn. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_preserving_one_actual_twin_pair_forces_a_single_mass_coefficient_in_the_Dirac_Hamiltonian
import Theorems.Thm_APFSeeker_the_twin_sector_carries_only_a_common_phase_at_rest_and_is_left_by_any_first_axis_step_of_the_generator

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

theorem arbitraryMass (v : Spinor) (μ : ℝ) :
    ((μ : ℂ) • betaM)ᴴ = (μ : ℂ) • betaM ∧ AxisEven ((μ : ℂ) • betaM) ∧
    OnTwin (((μ : ℂ) • betaM) *ᵥ twin v) := by
  refine ⟨?_,(exactMix _).mpr ⟨_,_,sameExchange _⟩,?_⟩
  · simp [betaM,fromBlocks_conjTranspose]
  · rw [Matrix.smul_mulVec,betaTwin]
    intro j
    simp [twin,split]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool,
      let w := startLeg 0 0
      HeldGrid138.OriginalRun C hr b 0 ∧ served C hr b w home a ∧
      (∀ n, Complete C hr b (runFrame w n) (mirror^[n] home)) ∧
      (∀ k i, Cells151.bit (mirror^[4] home) (.inr (Timed150.j k i)) =
        Cells151.bit home (.inr (Timed150.j k (halfTurnRenaming i)))) ∧
      (InClass C gTwo (launch b) ⟨gTwo,(runFrame w 4).append
        (Cells151.readCell (.inr (Timed150.j 0 3)))⟩ ↔
        ¬ InClass C gTwo (launch b) ⟨gTwo,w.append
        (Cells151.readCell (.inr (Timed150.j 0 3)))⟩) ∧
      cuts home = twin (asSpinor (reading home)) ∧
      cuts (mirror^[6] home) = (-Complex.I) • cuts home ∧
      (∀ μ : ℝ, OnTwin (((μ : ℂ) • betaM) *ᵥ cuts home)) ∧
      diracRound 0 (0,0,0) 1 *ᵥ cuts home = cuts home ∧
      diracRound (Real.pi/2) (0,0,0) 1 *ᵥ cuts home = cuts (mirror^[6] home) ∧
      Function.Injective (fun i : Fin 8 => Cells151.residual C (mirror^[i.val] home)) := by
  obtain ⟨a,u⟩ := originalPair C hc hr
  refine ⟨a,?_⟩
  intro b
  obtain ⟨o,h⟩ := u b
  refine ⟨o,h,fun n => (frameRun h n).1.1,(actualTwin h).2.1,(actualTwin h).2.2,
    link h,phaseWitness h,?_,?_,?_,paidEight h⟩
  · rw [link h]
    exact fun μ => (arbitraryMass _ μ).2.2
  · rw [link h]
    simpa using restAction (asSpinor (reading home)) 0 1
  · rw [phaseWitness h, link h]
    have t := restAction (asSpinor (reading home)) (Real.pi/2) 1
    rw [Complex.exp_mul_I] at t
    simpa using t

end Seeker.Mass206
