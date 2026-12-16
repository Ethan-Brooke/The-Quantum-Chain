/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_joint_field_turn_and_actual_round_are_the_ones_read_by_the_two_modes
title: The full spatial targets and the calculated modal pair refer to the same reached joint, row and axis order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The full spatial targets and the calculated modal pair refer to the same reached joint, row and axis order. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_physical_two_nodes_force_zero_exchange_on_any_unbroken_flight_even_after_a_delay
import Definitions.Def_APFSeeker_TheJointFieldOnTheUninterruptedFlightAndItsTwoSeparatedEnds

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

theorem projected (u : Bool) (n : ℕ) (p : V3) :
    (if u then (flight n site p).1 else (flight n site p).2) = actual u n p := by
  cases u <;> rfl

theorem projection (u : Bool) (n : ℕ) (c d : ℂ) :
    let X := mix c d (flight n)
    (fun p => if u then (X site p).1 else (X site p).2) = turnAt c d (actual u n) ∧
    (fun p => if u then (Mirror209.round X site p).1 else (Mirror209.round X site p).2) =
      cRound (turnAt c d (actual u n)) := by
  cases u <;> exact ⟨rfl,rfl⟩

theorem normalized (a : Momentum) (u : Bool) (n : ℕ) :
    let v := reading a (actual u n)
    let w := reading (shifted a) (actual u n)
    toVec (cleanRound a v) = roundM a *ᵥ toVec v ∧
    toVec (cleanRound (shifted a) w) = roundM (reflected a) *ᵥ toVec w ∧
    v ≠ 0 ∧ w ≠ 0 := by
  have s : roundM (shifted a) = roundM (reflected a) :=
    the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed _ _ _
  refine ⟨?_,?_,carried _ _ _,carried _ _ _⟩
  · exact (the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn _ _).symm
  · rw [← s]
    exact (the_rounds_matrix_acts_as_the_symbol_over_the_eighth_turn _ _).symm

theorem uniqueFit (u : Bool) (n : ℕ) (c d : ℂ) :
    (∀ a, reading a (cRound (turnAt c d (actual u n))) =
      reading a (actual u (n+1))) ↔ c = 1 ∧ d = 0 := by
  refine ⟨fun e => (freeIff _ _ _ _).mp (e 0),?_⟩
  rintro ⟨rfl,rfl⟩ a
  have h : turnAt 1 0 (actual u n) = actual u n := by
    funext p
    simp [turnAt,spin]
  rw [h,actualStep]

theorem angleFit (u : Bool) (n : ℕ) (μ : ℝ) :
    (∀ a, reading a (cRound (turnAt (Real.cos μ) (Real.sin μ) (actual u n))) =
      reading a (actual u (n+1))) ↔ Real.cos μ = 1 ∧ Real.sin μ = 0 := by
  rw [uniqueFit]
  simp only [Complex.ofReal_eq_one,Complex.ofReal_eq_zero]
end

end Seeker.Hands213
