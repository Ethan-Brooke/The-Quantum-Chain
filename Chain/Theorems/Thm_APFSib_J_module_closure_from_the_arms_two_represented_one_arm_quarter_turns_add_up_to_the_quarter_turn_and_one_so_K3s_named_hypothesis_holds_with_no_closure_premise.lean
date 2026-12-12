/-
APF Foundation Ledger — theorem node (Sib, 2026-12-03; master header 2026-12-10; not gated, not reviewed)
name: APFSib_J_module_closure_from_the_arms_two_represented_one_arm_quarter_turns_add_up_to_the_quarter_turn_and_one_so_K3s_named_hypothesis_holds_with_no_closure_premise
title: J-module closure from the arms: two represented one-arm quarter-turns add up to the quarter-turn and one, so K3's named hypothesis holds with no closure premise
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-03, on the author's direction to read K3 as K2 was read. Paper 5 Supplement v7.33,
 the J-module closure clause (clause 23) and K3's named hypothesis.
status: PROVED (standard axioms). For any rings; nothing here is a world.
statement: Let two elements add up to one (the two arms' parts), and let a one-arm quarter-turn be the
 quarter-turn on one part and the unit on the other. If both one-arm quarter-turns are in the image of a ring
 map, their preimages' sum less one is sent to the quarter-turn; where the parts are idempotent, annihilate
 each other and the second commutes with the quarter-turn, the two compose to the quarter-turn. So for a
 faithful map and a quarter-turn commuting with the image, K3's named hypothesis holds with no closure
 premise, and that sum less one is central and squares to minus one. For real algebras one represented turn
 off the axis is enough. A central element squaring to minus one passes to the image of every onto ring map.
 Where two is a unit, a quarter-turn is congruent to the unit modulo no proper left ideal. Conjugation by a
 central quarter-turn whose adjoint is its negative changes no element.
note: Whether the Supplement's germ supplies the two one-arm quarter-turns as represented elements is a
 reading and is not typed here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K3s_named_hypothesis_gives_one_central_element_squaring_to_minus_one_and_holds_for_some_quarter_turn_just_when_the_map_is_faithful_and_the_algebra_has_one
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFSib.ClosureFromArms

open APFSib.K3Cut

/-- If both one-arm quarter-turns are in the image, their sum less one is sent to the quarter-turn. -/
theorem two_one_arm_quarter_turns_in_the_image_add_up_to_the_quarter_turn_and_one
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (J Q₁ Q₂ : B) (hQ : Q₁ + Q₂ = 1)
    (a₁ a₂ : A) (h₁ : π a₁ = J * Q₁ + Q₂) (h₂ : π a₂ = Q₁ + J * Q₂) :
    π (a₁ + a₂ - 1) = J := by
  have e : J * Q₁ + Q₂ + (Q₁ + J * Q₂) = J * (Q₁ + Q₂) + (Q₁ + Q₂) := by
    rw [mul_add]; abel
  rw [map_sub, map_add, map_one, h₁, h₂, e, hQ, mul_one, add_sub_cancel_right]

/-- Where the two parts are idempotent, annihilate each other, and the second commutes with the
quarter-turn, the two one-arm quarter-turns compose to the quarter-turn. -/
theorem two_one_arm_quarter_turns_compose_to_the_quarter_turn
    {B : Type*} [Ring B] (J Q₁ Q₂ : B) (hQ : Q₁ + Q₂ = 1) (h11 : Q₁ * Q₁ = Q₁) (h22 : Q₂ * Q₂ = Q₂)
    (h12 : Q₁ * Q₂ = 0) (h21 : Q₂ * Q₁ = 0) (hJ2 : J * Q₂ = Q₂ * J) :
    (J * Q₁ + Q₂) * (Q₁ + J * Q₂) = J := by
  have e1 : J * Q₁ * Q₁ = J * Q₁ := by rw [mul_assoc, h11]
  have e2 : J * Q₁ * (J * Q₂) = 0 := by
    rw [hJ2, mul_assoc, ← mul_assoc Q₁, h12, zero_mul, mul_zero]
  have e3 : Q₂ * (J * Q₂) = J * Q₂ := by rw [← mul_assoc, ← hJ2, mul_assoc, h22]
  rw [add_mul, mul_add, mul_add, e1, e2, h21, e3, add_zero, zero_add, ← mul_add, hQ, mul_one]

/-- For a faithful map and a quarter-turn that commutes with the image: with both one-arm quarter-turns
in the image, K3's named hypothesis holds. No closure premise is asked. -/
theorem with_two_one_arm_quarter_turns_represented_the_named_hypothesis_holds_with_no_closure_premise
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (hπ : Function.Injective π)
    (J Q₁ Q₂ : B) (hJ : J * J = -1) (hcomm : ∀ a : A, J * π a = π a * J) (hQ : Q₁ + Q₂ = 1)
    (a₁ a₂ : A) (h₁ : π a₁ = J * Q₁ + Q₂) (h₂ : π a₂ = Q₁ + J * Q₂) :
    QuarterTurnOnAFaithfulImage π J :=
  ⟨hπ, hJ, hcomm,
    (APFSib.DescentBackwards.an_element_keeps_the_image_of_a_ring_map_just_when_it_lies_in_the_image π J).mpr
      ⟨a₁ + a₂ - 1,
        two_one_arm_quarter_turns_in_the_image_add_up_to_the_quarter_turn_and_one π J Q₁ Q₂ hQ a₁ a₂ h₁ h₂⟩⟩

/-- And the sum of the two preimages less one is central and squares to minus one. -/
theorem the_sum_of_the_two_one_arm_quarter_turns_less_one_is_central_and_squares_to_minus_one
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (hπ : Function.Injective π)
    (J Q₁ Q₂ : B) (hJ : J * J = -1) (hcomm : ∀ a : A, J * π a = π a * J) (hQ : Q₁ + Q₂ = 1)
    (a₁ a₂ : A) (h₁ : π a₁ = J * Q₁ + Q₂) (h₂ : π a₂ = Q₁ + J * Q₂) :
    (∀ a : A, (a₁ + a₂ - 1) * a = a * (a₁ + a₂ - 1)) ∧ (a₁ + a₂ - 1) * (a₁ + a₂ - 1) = -1 := by
  have hj := two_one_arm_quarter_turns_in_the_image_add_up_to_the_quarter_turn_and_one π J Q₁ Q₂ hQ a₁ a₂ h₁ h₂
  refine ⟨fun a => hπ ?_, hπ ?_⟩
  · rw [map_mul, map_mul, hj, hcomm a]
  · rw [map_mul, hj, hJ, map_neg, map_one]

/-- For real algebras, one represented turn off the axis gives the quarter-turn. -/
theorem one_represented_turn_off_the_axis_gives_the_quarter_turn
    {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B] (π : A →ₐ[ℝ] B) (J : B) (c s : ℝ)
    (hs : s ≠ 0) (a : A) (h : π a = c • (1 : B) + s • J) :
    π (s⁻¹ • (a - c • (1 : A))) = J := by
  rw [map_smul, map_sub, map_smul, map_one, h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs,
    one_smul]

/-- A central element squaring to minus one passes to the image of every onto ring map. -/
theorem a_central_square_root_of_minus_one_passes_to_the_image_of_every_onto_ring_map
    {E A : Type*} [Ring E] [Ring A] (q : E →+* A) (hq : Function.Surjective q)
    (h : HasCentralSquareRootOfMinusOne E) : HasCentralSquareRootOfMinusOne A := by
  obtain ⟨J, hJ, hc⟩ := h
  refine ⟨q J, by rw [← map_mul, hJ, map_neg, map_one], fun a => ?_⟩
  obtain ⟨e, rfl⟩ := hq a
  rw [← map_mul, ← map_mul, hc e]

/-- Where two is a unit, a quarter-turn is congruent to the unit modulo no proper left ideal. -/
theorem a_quarter_turn_is_congruent_to_the_unit_modulo_no_proper_left_ideal
    {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (J : R) (hJ : J * J = -1) (I : Ideal R)
    (h : J - 1 ∈ I) : I = ⊤ := by
  have h3 : (J + 1) * (J - 1) ∈ I := I.mul_mem_left _ h
  have h4 : (J + 1) * (J - 1) = -(1 + 1) := by
    rw [add_mul, mul_sub, mul_sub, hJ, mul_one, one_mul, mul_one]; abel
  rw [h4, one_add_one_eq_two] at h3
  exact Ideal.eq_top_of_isUnit_mem I h3 h2.neg

/-- Conjugation by a central quarter-turn whose adjoint is its negative changes no element. -/
theorem conjugation_by_a_central_quarter_turn_whose_adjoint_is_its_negative_changes_no_element
    {A : Type*} [Ring A] [StarRing A] (j : A) (hj : j * j = -1) (hc : ∀ a : A, j * a = a * j)
    (hs : star j = -j) (a : A) : star j * a * j = a := by
  rw [hs, neg_mul, neg_mul, hc a, mul_assoc, hj, mul_neg, mul_one, neg_neg]

end APFSib.ClosureFromArms
