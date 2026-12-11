/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper5_K4_two_numbers_with_no_shared_turn_meet_all_but_the_first_order_clause
title: The small joint with no shared quarter turn meets commuting and generating, and fails the first-order clause and the one-number condition; its two quarter turns are neither one nor opposite
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state and in
 Def_APFPaper5_K4_TwoNumbersWithNoSharedTurn.
status: PROVED of a SUPPLIED model built to fail. It shows that the first-order clause (pass 91) and
 the one-number condition (pass 90) cannot be dropped from their theorems: the other hypotheses hold
 here and the conclusion does not. No declared input is consumed.
consumes_inputs: none.
statement:
 - (the_two_turns_of_the_small_joint, each_turn_of_the_small_joint_is_an_operation) each quarter turn
   is additive, homogeneous, taken twice the reverse; the two go with each other and are operations.
 - (everything_in_the_small_joint_is_built_from_its_start) generating.
 - (the_two_turns_of_the_small_joint_are_neither_one_nor_opposite) the conclusion fails.
 - (an_eighth_turn_of_both_is_not_first_order_on_the_small_joint) the first-order clause fails at the
   start.
 - (no_operation_of_the_small_joint_leaves_one_two_part_number) the third condition of pass 90 fails.
not claimed: that any composite is this joint; anything of the two-sheet carrier of 2026-11-13 beyond
 this corner. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper5_K4_TwoNumbersWithNoSharedTurn
import Definitions.Def_APFPaper5_K3_FirstOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.K4

theorem the_two_turns_of_the_small_joint :
    (∀ x : Apart, apartTurn1 (apartTurn1 x) = -x) ∧ (∀ x : Apart, apartTurn2 (apartTurn2 x) = -x) ∧
      (∀ x y : Apart, apartTurn1 (x + y) = apartTurn1 x + apartTurn1 y) ∧
      (∀ x y : Apart, apartTurn2 (x + y) = apartTurn2 x + apartTurn2 y) ∧
      (∀ (c : ℝ) (x : Apart), apartTurn1 (c • x) = c • apartTurn1 x) ∧
      (∀ (c : ℝ) (x : Apart), apartTurn2 (c • x) = c • apartTurn2 x) ∧
      (∀ x : Apart, apartTurn1 (apartTurn2 x) = apartTurn2 (apartTurn1 x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    ext <;> simp [apartTurn1]
  · intro x
    ext <;> simp [apartTurn2]
  · intro x y
    ext <;> simp [apartTurn1] <;> ring
  · intro x y
    ext <;> simp [apartTurn2] <;> ring
  · intro c x
    ext <;> simp [apartTurn1]
  · intro c x
    ext <;> simp [apartTurn2]
  · intro x
    ext <;> simp [apartTurn1, apartTurn2]

theorem each_turn_of_the_small_joint_is_an_operation :
    IsApartOp apartTurn1 ∧ IsApartOp apartTurn2 := by
  obtain ⟨_, _, a1, a2, s1, s2, c⟩ := the_two_turns_of_the_small_joint
  exact ⟨⟨a1, s1, fun _ => rfl, fun x => (c x).symm⟩, ⟨a2, s2, fun x => c x, fun _ => rfl⟩⟩

/-- Everything in the small joint is built from its start by operations, adding and multiples. -/
theorem everything_in_the_small_joint_is_built_from_its_start (R : Apart → Prop)
    (he : R apartStart) (hop : ∀ F : Apart → Apart, IsApartOp F → ∀ x : Apart, R x → R (F x))
    (hadd : ∀ x y : Apart, R x → R y → R (x + y))
    (hsmul : ∀ (c : ℝ) (x : Apart), R x → R (c • x)) (x : Apart) : R x := by
  obtain ⟨op1, op2⟩ := each_turn_of_the_small_joint_is_an_operation
  have e1 : R (apartTurn1 apartStart) := hop apartTurn1 op1 _ he
  have e2 : R (apartTurn2 apartStart) := hop apartTurn2 op2 _ he
  have e12 : R (apartTurn1 (apartTurn2 apartStart)) := hop apartTurn1 op1 _ e2
  have hx : x = x.1 • apartStart + x.2.1 • apartTurn1 apartStart +
      x.2.2.1 • apartTurn2 apartStart + x.2.2.2 • apartTurn1 (apartTurn2 apartStart) := by
    ext <;> simp [apartStart, apartTurn1, apartTurn2]
  rw [hx]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hsmul _ _ he) (hsmul _ _ e1)) (hsmul _ _ e2))
    (hsmul _ _ e12)

/-- The two quarter turns of the small joint are neither one nor opposite. -/
theorem the_two_turns_of_the_small_joint_are_neither_one_nor_opposite :
    apartTurn2 apartStart ≠ apartTurn1 apartStart ∧
      apartTurn2 apartStart ≠ -(apartTurn1 apartStart) := by
  constructor
  · intro h
    have k := congrArg (fun v : Apart => v.2.1) h
    norm_num [apartTurn1, apartTurn2, apartStart] at k
  · intro h
    have k := congrArg (fun v : Apart => v.2.1) h
    norm_num [apartTurn1, apartTurn2, apartStart] at k

/-- An eighth turn of both is not first order on the small joint, at its start. -/
theorem an_eighth_turn_of_both_is_not_first_order_on_the_small_joint :
    ¬ APFPaper5.K3.FirstOrder
      (fun v : Apart => v + apartTurn1 v + apartTurn2 v + apartTurn1 (apartTurn2 v)) apartStart := by
  rintro ⟨α, β, h⟩
  have a := congrArg (fun v : Apart => v.2.1) h
  have b := congrArg (fun v : Apart => v.2.2.2) h
  norm_num [apartTurn1, apartTurn2, apartStart] at a b
  linarith

/-- No operation of the small joint leaves its start and leaves of anything one two-part number. -/
theorem no_operation_of_the_small_joint_leaves_one_two_part_number :
    ¬ ∃ P : Apart → Apart, IsApartOp P ∧ P apartStart = apartStart ∧
      ∀ x : Apart, ∃ a b : ℝ, P x = a • apartStart + b • apartTurn1 apartStart := by
  rintro ⟨P, ⟨_, _, _, hP2⟩, hPe, hP⟩
  obtain ⟨a, b, hab⟩ := hP (apartTurn2 apartStart)
  have k := hP2 apartStart
  rw [hPe, hab] at k
  have t := congrArg (fun v : Apart => v.2.2.1) k
  norm_num [apartTurn1, apartTurn2, apartStart] at t

end APFPaper5.K4
