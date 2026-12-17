/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_two_fourier_values_of_each_reached_row_are_the_walk_and_its_opposite_hand
title: After removing the one common gain the two full spinors follow Sib’s opposite rounds for every momentum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: After removing the one common gain the two full spinors follow Sib’s opposite rounds for every momentum. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_finite_field_reading_transports_by_the_exact_complex_symbol_at_every_momentum

set_option autoImplicit false

namespace Seeker.Hands213
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.MarkGrid (ahead behind)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Relay212
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem gainLive : factor ≠ 0 := by
  intro h
  have a := congrArg Complex.re h
  norm_num [factor] at a

theorem byMatrix (a : Momentum) (v : C2) :
    toVec (symb a v) = factor • (roundM a *ᵥ toVec v) := by
  rw [the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn]
  funext j
  fin_cases j
  · exact (mul_inv_cancel_left₀ gainLive (symb a v).1).symm
  · exact (mul_inv_cancel_left₀ gainLive (symb a v).2).symm

theorem rawStep (a : Momentum) (u : Bool) (n : ℕ) :
    reading a (actual u (n+1)) = symb a (reading a (actual u n)) := by
  rw [actualStep,roundLaw _ _ (actualSpace u n).1]

theorem bothHands (a : Momentum) (u : Bool) (n : ℕ) :
    toVec (reading a (actual u (n+1))) =
      factor • (roundM a *ᵥ toVec (reading a (actual u n))) ∧
    toVec (reading (shifted a) (actual u (n+1))) =
      factor • (roundM (reflected a) *ᵥ toVec (reading (shifted a) (actual u n))) := by
  rw [rawStep,rawStep,byMatrix,byMatrix]
  simp only [shifted,reflected,
    the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed,
    and_self]

theorem readLaunch (a : Momentum) (u : Bool) :
    reading a (actual u 0) = loadRow u := by
  rw [actualEq]
  exact pointRead a _

theorem nonzeroStep (a : Momentum) (v : C2) (h : v ≠ 0) : symb a v ≠ 0 := by
  intro e
  have z : toVec (0 : C2) = 0 := by funext j; fin_cases j <;> rfl
  have d := byMatrix a v
  rw [e,z] at d
  have w := (smul_eq_zero.mp d.symm).resolve_left gainLive
  have t := congrArg (fun y => roundBackM a *ᵥ y) w
  simp only [Matrix.mulVec_mulVec,the_round_reversed_undoes_the_round,Matrix.one_mulVec,
    Matrix.mulVec_zero] at t
  exact h (Prod.ext (congrFun t 0) (congrFun t 1))

theorem carried (a : Momentum) (u : Bool) (n : ℕ) : reading a (actual u n) ≠ 0 := by
  induction n with
  | zero =>
    rw [readLaunch]
    cases u <;> simp [loadRow,selectRow,toC,origin]
  | succ n ih =>
    rw [rawStep]
    exact nonzeroStep _ _ ih
end

end Seeker.Hands213
