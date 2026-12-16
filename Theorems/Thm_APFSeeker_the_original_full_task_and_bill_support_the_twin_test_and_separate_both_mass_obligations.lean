/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_original_full_task_and_bill_support_the_twin_test_and_separate_both_mass_obligations
title: The original paid twin calibrates the exchange but a literal rest output forces a zero local term
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: The original paid twin calibrates the exchange but a literal rest output forces a zero local term. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_momentum_independent_local_action_on_the_reached_twin_reading_gives_the_Dirac_walk
import Theorems.Thm_APFSeeker_the_moving_round_escapes_the_raw_twin_relation_even_when_the_local_term_preserves_it
import Theorems.Thm_APFSeeker_a_literal_output_in_the_original_two_sign_reading_excludes_simultaneous_mixing_and_propagation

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

theorem twinCondition {C : NNReal} {hr : Respects C} {b : Bool}
    {w : LocalWord} {s : Room} {a : Pair} (h : served C hr b w s a) :
    OnTwin (cuts s) := by
  rw [link h]
  exact fun _ => rfl

theorem restInSigns {C : NNReal} {hr : Respects C} {b : Bool}
    {w w' : LocalWord} {s t : Room} {a a' : Pair}
    (h : served C hr b w s a) (g : served C hr b w' t a')
    (c : ℝ) (nz : c ≠ 0) (M : M4) (fit : EightChecks c M)
    (hit : offer c M (free (0,0,0)) *ᵥ cuts s = cuts t) : M = 0 := by
  have p : OnTwin (offer c M (free (0,0,0)) *ᵥ cuts s) := hit.symm ▸ twinCondition g
  obtain ⟨θ,_,hm,_⟩ := uniqueShape h c nz M fit p
  have z := fit.1
  rw [hm,rest.1] at z hit
  have r := literal h c (Real.sin θ) nz (circle c (Real.sin θ) z) t
    (congrFun hit (.inl 0))
  rw [hm,r,Complex.ofReal_zero,zero_smul]

theorem onOriginal (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool,
      HeldGrid138.OriginalRun C hr b 0 ∧ served C hr b (startLeg 0 0) home a ∧
      (∀ n, Complete C hr b (runFrame (startLeg 0 0) n) (mirror^[n] home)) ∧
      ∀ (c : ℝ), c ≠ 0 → ∀ M : M4, EightChecks c M →
      (OnTwin (offer c M (free (0,0,0)) *ᵥ cuts home) →
        (∃ θ : ℝ, Real.cos θ = c ∧ M = (Real.sin θ : ℂ) • betaM ∧
          ∀ k : Mom, offer c M (free k) = diracRound θ k 1) ∧
        ∀ (z : ℂ) (v : Spinor),
          offer c M (free (xP (Real.pi/2))) *ᵥ cuts home ≠ z • twin v) ∧
      (∀ (u : LocalWord) (t : Room) (d : Pair),
        served C hr b ((startLeg 0 0).append u) t d →
        offer c M (free (0,0,0)) *ᵥ cuts home = cuts t → M = 0) := by
  obtain ⟨a,r⟩ := originalPair C hc hr
  refine ⟨a,?_⟩
  intro b
  obtain ⟨o,h⟩ := r b
  refine ⟨o,h,fun n => (frameRun h n).1.1,?_⟩
  intro c nz M fit
  refine ⟨?_,fun _ _ _ g hit => restInSigns h g c nz M fit hit⟩
  intro p
  refine ⟨uniqueShape h c nz M fit p,anyScalar h c nz M ?_⟩
  rw [link h] at p ⊢
  exact extract c M _ p

end Seeker.Mass206
