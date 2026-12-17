/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_keeping_the_first_output_real_at_rest_identifies_the_scalar_exchange_on_one_held_sample
title: One real rest coordinate forces equal exchange in the simultaneous output chart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: One real rest coordinate forces equal exchange in the simultaneous output chart. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoSimultaneousOutputColumnsOfTheHeldRingsAndTheirCommonKnock
import Theorems.Thm_APFSeeker_the_same_momentum_independent_local_action_on_the_reached_twin_reading_gives_the_Dirac_walk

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

theorem realCoordinate (s : Room) (c : ℝ) (p q : ℂ) :
    (offer c (blockMix p q) 1 *ᵥ hands s) (.inl 0) =
    (c : ℂ) * (reading s).r + p * (reading s).x := by
  rw [offer,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,blockMix,fromBlocks_mulVec]
  simp [hands,chart,split,Function.comp_def,Matrix.smul_mulVec,outputA,outputB]
  linear_combination -(p * (reading s).x) * Complex.I_sq

theorem symmetry (s : Room) (c : ℝ) (nz : c ≠ 0) (M : M4) (fit : EightChecks c M)
    (p : ((offer c M (free (0,0,0)) *ᵥ hands s) (.inl 0)).im = 0) :
    ∃ t : ℝ, M = (t : ℂ) • betaM ∧ c^2 + t^2 = 1 := by
  obtain ⟨sa,ev⟩ := eightForce c nz M fit
  obtain ⟨u,v,rfl⟩ := onlyMix M ev
  rw [rest.1,realCoordinate] at p
  have h : u.im = 0 := by
    have z : ((reading s).x : ℝ) ≠ 0 := by
      simp [reading,APFMark.Inside.numOfTwo,APFMark.Inside.signZ]
      split <;> norm_num
    simp [Complex.mul_im,z] at p
    exact p
  have e : conj u = v := by
    have t := congrArg (fun A : M4 => A (.inr 0) (.inl 0)) sa
    simpa [blockMix,Matrix.conjTranspose_apply] using t
  have k := Complex.conj_eq_iff_im.mpr h
  rw [k] at e
  subst v
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp k
  have g : blockMix u u = ((-r : ℝ) : ℂ) • betaM := by
    rw [sameExchange,Complex.ofReal_neg,neg_neg,hr]
  refine ⟨-r,g,circle c (-r) ?_⟩
  have y := fit.1
  rwa [g,rest.1] at y

end Seeker.Mass206
