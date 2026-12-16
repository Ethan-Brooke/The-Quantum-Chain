/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_a_literal_output_in_the_original_two_sign_reading_excludes_simultaneous_mixing_and_propagation
title: A literal sign output at rest precludes simultaneous exchange and propagation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: A literal sign output at rest precludes simultaneous exchange and propagation. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_preserving_one_actual_twin_pair_forces_a_single_mass_coefficient_in_the_Dirac_Hamiltonian
import Theorems.Thm_APFSeeker_the_single_local_exchange_coefficient_and_the_moving_coefficient_lie_on_one_circle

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

theorem signSquares (s : Room) :
    (asSpinor (reading s) 0).re ^ 2 = 1 ∧ (asSpinor (reading s) 0).im ^ 2 = 1 := by
  have u : ∀ b : Bool, (APFMark.Inside.signZ b : ℝ) ^ 2 = 1 := by
    intro b
    cases b <;> simp [APFMark.Inside.signZ]
  simp [asSpinor,reading,APFMark.Inside.numOfTwo,u]

theorem noOverlap (z : ℂ) (c d : ℝ) (a : z.re ^ 2 = 1) (b : z.im ^ 2 = 1)
    (h : c ^ 2 + d ^ 2 = 1) (g : (c * z.re + d * z.im) ^ 2 = 1) :
    c = 0 ∨ d = 0 := by
  have h1 : c * d * z.re * z.im = 0 := by
    linear_combination (g - c^2 * a - d^2 * b - h) / 2
  have x : z.re ≠ 0 := by intro f; simp [f] at a
  have y : z.im ≠ 0 := by intro f; simp [f] at b
  simpa [mul_eq_zero,x,y] using h1

theorem literal {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord}
    {s : Room} {a : Pair} (u : served C hr b w s a)
    (c d : ℝ) (nz : c ≠ 0) (h : c ^ 2 + d ^ 2 = 1) (t : Room)
    (read : (offer c ((d : ℂ) • betaM) 1 *ᵥ cuts s) (.inl 0) =
      asSpinor (reading t) 0) : d = 0 := by
  rw [link u,offer,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,betaTwin] at read
  have z := (signSquares t).1
  rw [← read] at z
  apply (noOverlap _ c d (signSquares s).1 (signSquares s).2 h ?_).resolve_left nz
  simpa [twin,split,Complex.mul_re,Complex.mul_im] using z

end Seeker.Mass206
