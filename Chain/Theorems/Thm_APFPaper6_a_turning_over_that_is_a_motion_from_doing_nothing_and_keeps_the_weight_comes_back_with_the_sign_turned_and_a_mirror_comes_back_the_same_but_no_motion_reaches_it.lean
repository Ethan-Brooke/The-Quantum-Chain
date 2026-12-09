/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFPaper6_a_turning_over_that_is_a_motion_from_doing_nothing_and_keeps_the_weight_comes_back_with_the_sign_turned_and_a_mirror_comes_back_the_same_but_no_motion_reaches_it
title: A turning-over that is a motion from doing nothing and keeps the weight comes back with the sign turned; a mirror comes back the same, but no motion reaches it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 3 December, 18:14 Pacific: "Sign turned - agree. Let's use the
 polarization work to go farther here and derive this", answering whether a held side turned over and brought
 back is the same or the same with a sign turned (record 104). This seat's picture of 18:11: the held thing as an
 arrow on a line, the side reading the line and not the sign, as a polarizer reads linear polarization and not
 the sign of the field. Def_APFPaper6_TurnRule: a way's number is a two-part number; the weight is the sum of the
 squares of its parts. Sib's file of 17:33 (APFSib, a pair of readings steps by the quarter turn exactly when a
 reading is turned over by the step done twice). This seat's pass 349: a step that adds and goes with the knock
 is a product, and the mirror turns the knock round.
status: The statements are about real-linear maps of the plane of two-part numbers, written as two by two real
 tables. That the held thing is such a number, that the side reads its line, that the two sides are square to
 one another and that a turning-over is a motion are readings, named as hypotheses below; none is derived here.
statement: in words. A table loses nothing where its determinant is not nought, keeps the hand where it is above
 nought, and keeps the weight where its two columns are of length one and square to one another.
 1. A motion from doing nothing (tables that change continuously, start at doing nothing and lose nothing along
    the way) ends at a table that keeps the hand.
 2. A table that keeps the weight and keeps the hand is a turn: its first column is (a, c) and its second is
    (-c, a).
 3. A turn that takes some line to the line square to it, done twice, is the reverse of every number.
 4. A mirror (first column (a, c), second (c, -a), with a squared plus c squared one) done twice is doing nothing,
    and it does not keep the hand: its determinant is minus one.
 5. Composed: a turning-over that is a motion from doing nothing, keeps the weight, and takes some line to the line
    square to it, done twice, takes every number to its reverse. Over and back, the held thing is the same with a
    sign turned.
note: Read through linear polarization: a field in the plane, a polarizer that reads its line and not its sign, a
 rotator that turns it a little at a time, and a mirror that cannot be reached that way; turned to the square line
 and turned again, the field comes back with its sign turned. The motion hypothesis is the step that decides it:
 without it the mirror meets the other hypotheses and comes back the same. It is taken in the real plane of
 two-part numbers; a path through complex tables is not covered. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFPaper6.SignTurnedByMotion

open Matrix

/-- Statement 1. -/
theorem a_motion_from_doing_nothing_that_loses_nothing_keeps_the_hand
    (γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hloss : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).det ≠ 0) : 0 < (γ 1).det := by
  by_contra hneg'
  have hneg : (γ 1).det ≤ 0 := not_lt.mp hneg'
  have hf : Continuous fun t => (γ t).det := hγ.matrix_det
  have h0' : (γ 0).det = 1 := by rw [h0, Matrix.det_one]
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun t => (γ t).det) 1) ((fun t => (γ t).det) 0) := by
    refine ⟨hneg, ?_⟩
    show (0 : ℝ) ≤ (γ 0).det
    rw [h0']
    norm_num
  obtain ⟨t, ht, hzero⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf.continuousOn hmem
  exact hloss t ht hzero

/-- Statement 2. -/
theorem a_table_that_keeps_the_weight_and_the_hand_is_a_turn (a b c d : ℝ)
    (h1 : a ^ 2 + c ^ 2 = 1) (h2 : b ^ 2 + d ^ 2 = 1) (h3 : a * b + c * d = 0)
    (hdet : 0 < a * d - b * c) : d = a ∧ b = -c := by
  have hsq : (a * d - b * c) ^ 2 = 1 := by
    linear_combination (b ^ 2 + d ^ 2) * h1 + h2 - (a * b + c * d) * h3
  have hone : a * d - b * c = 1 := by
    have hx : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hx with h | h
    · linarith
    · linarith
  have hs : (b + c) ^ 2 + (d - a) ^ 2 = 0 := by linear_combination h1 + h2 - 2 * hone
  have hb : (b + c) ^ 2 = 0 := by linarith [sq_nonneg (b + c), sq_nonneg (d - a)]
  have hd : (d - a) ^ 2 = 0 := by linarith [sq_nonneg (b + c), sq_nonneg (d - a)]
  have hb' := sq_eq_zero_iff.mp hb
  have hd' := sq_eq_zero_iff.mp hd
  constructor <;> linarith

/-- Statement 3. -/
theorem a_turn_that_takes_a_line_to_the_line_square_to_it_done_twice_is_the_reverse
    (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) (v1 v2 : ℝ) (hv : v1 ≠ 0 ∨ v2 ≠ 0)
    (hperp : (a * v1 - c * v2) * v1 + (c * v1 + a * v2) * v2 = 0) (w1 w2 : ℝ) :
    a * (a * w1 - c * w2) - c * (c * w1 + a * w2) = -w1 ∧
      c * (a * w1 - c * w2) + a * (c * w1 + a * w2) = -w2 := by
  have hpos : 0 < v1 ^ 2 + v2 ^ 2 := by
    rcases hv with hv | hv
    · have := mul_self_pos.mpr hv
      nlinarith [sq_nonneg v2]
    · have := mul_self_pos.mpr hv
      nlinarith [sq_nonneg v1]
  have ha : a = 0 := by
    have hm : a * (v1 ^ 2 + v2 ^ 2) = 0 := by linear_combination hperp
    rcases mul_eq_zero.mp hm with hm | hm
    · exact hm
    · linarith
  subst ha
  have hc : c ^ 2 = 1 := by linear_combination h
  constructor
  · linear_combination (-w1) * hc
  · linear_combination (-w2) * hc

/-- Statement 4. -/
theorem a_mirror_done_twice_is_doing_nothing_and_does_not_keep_the_hand
    (a c : ℝ) (h : a ^ 2 + c ^ 2 = 1) (w1 w2 : ℝ) :
    a * (a * w1 + c * w2) + c * (c * w1 - a * w2) = w1 ∧
      c * (a * w1 + c * w2) - a * (c * w1 - a * w2) = w2 ∧
      a * (-a) - c * c = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination w1 * h
  · linear_combination w2 * h
  · linear_combination -h

/-- Statement 5. -/
theorem a_turning_over_that_is_a_motion_and_keeps_the_weight_comes_back_with_the_sign_turned
    (γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hloss : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).det ≠ 0)
    (hw1 : γ 1 0 0 ^ 2 + γ 1 1 0 ^ 2 = 1) (hw2 : γ 1 0 1 ^ 2 + γ 1 1 1 ^ 2 = 1)
    (hw3 : γ 1 0 0 * γ 1 0 1 + γ 1 1 0 * γ 1 1 1 = 0)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) (hperp : (γ 1 *ᵥ v) ⬝ᵥ v = 0) :
    ∀ w : Fin 2 → ℝ, γ 1 *ᵥ (γ 1 *ᵥ w) = -w := by
  have hdet := a_motion_from_doing_nothing_that_loses_nothing_keeps_the_hand γ hγ h0 hloss
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨hd, hb⟩ := a_table_that_keeps_the_weight_and_the_hand_is_a_turn
    (γ 1 0 0) (γ 1 0 1) (γ 1 1 0) (γ 1 1 1) hw1 hw2 hw3 hdet
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hcon
    simp only [not_or, ne_eq, not_not] at hcon
    exact hv (funext (Fin.forall_fin_two.mpr ⟨hcon.1, hcon.2⟩))
  have hperp' : (γ 1 0 0 * v 0 - γ 1 1 0 * v 1) * v 0 + (γ 1 1 0 * v 0 + γ 1 0 0 * v 1) * v 1 = 0 := by
    have hp := hperp
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hp
    rw [hb, hd] at hp
    linear_combination hp
  intro w
  obtain ⟨e1, e2⟩ := a_turn_that_takes_a_line_to_the_line_square_to_it_done_twice_is_the_reverse
    (γ 1 0 0) (γ 1 1 0) hw1 (v 0) (v 1) hv' hperp' (w 0) (w 1)
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply]
    rw [hb, hd]
    linear_combination e1
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply]
    rw [hb, hd]
    linear_combination e2

end APFPaper6.SignTurnedByMotion
