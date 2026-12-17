/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_twin_sector_carries_only_a_common_phase_at_rest_and_is_left_by_any_first_axis_step_of_the_generator
title: At rest the literal mass round acts by a common phase and the first kinetic axis leaves the twin sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: At rest the literal mass round acts by a common phase and the first kinetic axis leaves the twin sector. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_single_paid_history_reads_the_two_twin_columns_and_their_common_reverse_quarter_turn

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

theorem restAction (v : Spinor) (μ t : ℝ) :
    diracRound μ (0,0,0) (t : ℂ) *ᵥ twin v =
      Complex.exp (-((t : ℂ) * μ) * Complex.I) • twin v := by
  rw [diracRound,fromBlocks_mulVec,Complex.exp_mul_I]
  funext j
  cases j <;>
    simp [kC,roundM,roundBackM,stepM,twin,split,
      Function.comp_def,Matrix.smul_mulVec] <;> ring

theorem escape (v : Spinor) (nv : v 0 ≠ 0) (μ : ℝ) :
    ¬ OnTwin (diracH μ (1,0,0) *ᵥ twin v) := by
  intro h
  have e := h 0
  simp [diracH,kDotG,twin,split,gX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e
  apply nv
  linear_combination e / 2

theorem noTwinTarget {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord}
    {s : Room} {a : Pair} (h : served C hr b w s a) (μ : ℝ)
    (u : Spinor) (d : ℂ) :
    diracH μ (1,0,0) *ᵥ cuts s ≠ d • twin u := by
  rw [link h]
  intro eq
  apply escape _ (firstNonzero s) μ
  rw [eq]
  intro j
  simp [twin,split]

end Seeker.Mass206
