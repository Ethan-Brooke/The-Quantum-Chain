/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_complex_from_phases_the_complex_matrices_meet_the_three_block_facts_and_the_world_of_record_under_the_tube_form_meets_every_hypothesis_at_every_place_by_its_own_words_and_makings
title: Complex from phases: the complex matrices of any rank above nought meet the three block facts, and the world of record under the tube form meets every hypothesis at every place, with its own words as the generating set and the first way's makings as the arms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
restated: 2026-12-04, HEADER ONLY, at the builder's report (MSG_builder_051) that the gate refused the header. The name
 line is set to the file's own name, and lines the header lacked are added. No declaration is changed: every
 line from the end of this comment on is the file as it was (sha256 of the file before: c0e43a35ffc3e8918a478d4dbbd3f0ad46d4de625e5a7a577f6a439a096fbd74).
source: CONSULTED FIRST. The author, to Sib, 2026-12-03 07:14 Pacific: "Good proceed", on the step put to him at
 07:12: "Type the world of record as an instance." The builder's file of 27 November: with the common quarter-turn
 left off the list, the world's words at a place generate every complex map of the joint. This seat's makings at
 a place (their sum, idempotence and adjoints) and its quarter-turn facts of 27 November.
status: Theorems about the complex matrices, and about the SUPPLIED world of record under the tube form. No
 declared input is used. Nothing is derived from the inputs. The readings taken are the real and imaginary parts
 of a map's entries; that the world's own two-ended score tells maps apart is this seat's file of November on
 clause 8 and is not joined here.
statement: in words.
 1. On the complex matrices of any rank above nought, with the conjugate transpose: every self-adjoint matrix
    that commutes with every matrix is a real multiple of the unit; a real multiple of the unit that is an adjoint
    times its matrix is at least nought; and no matrix but nought has its adjoint times itself nought.
 2. For a turn that commutes with every element and two arms, the one-arm turn applied twice is the turn applied
    twice on the first arm and the unit on the second.
 3. In the world of record under the tube form, at every place: with the entries' real and imaginary parts as
    readings, the world's words read by makings (the common quarter-turn left off) as the generating set, the
    common quarter-turn as the turn and the first way's two makings as the arms, every hypothesis of the theorem
    of 07:11 holds. The reading that sees the one-arm turn applied twice is of the map that carries the first
    way's side against the axis to its side with it.
 4. So that theorem gives, for the world of record, a central element squaring to minus one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_the_tube_form_clauses_9_11_and_30_to_32_at_every_place_and_every_two_places_and_clause_22_the_observable_action_is_faithful_up_to_a_common_factor
import Theorems.Thm_APFSib_complex_from_phases_a_turn_no_record_sees_on_the_whole_that_a_record_sees_applied_twice_to_one_arm_makes_a_one_block_real_algebra_with_an_adjoint_complex
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place APFOne.TubeJoint APFOne.TubeWords
open scoped ComplexOrder

namespace APFSib.ComplexFromPhasesAtAPlace

/-- 1. The complex matrices are one block. -/
theorem on_the_complex_matrices_a_self_adjoint_matrix_that_commutes_with_every_matrix_is_a_real_multiple_of_the_unit
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (z : Matrix n n ℂ) (hz : star z = z) (hcz : ∀ a : Matrix n n ℂ, z * a = a * z) :
    ∃ r : ℝ, z = r • (1 : Matrix n n ℂ) := by
  have hs : z ∈ Set.range (Matrix.scalar n) :=
    Matrix.mem_range_scalar_of_commute_single fun i i' _ => (hcz (Matrix.single i i' 1)).symm
  obtain ⟨c, rfl⟩ := hs
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have h00 := congrFun (congrFun hz i₀) i₀
  have him : c.im = 0 := by
    have h' := congrArg Complex.im h00
    simp [Matrix.star_apply] at h'
    linarith
  refine ⟨c.re, ?_⟩
  ext i j
  by_cases h : i = j
  · subst h
    simp [Complex.ext_iff, him]
  · simp [h]

/-- 1. A real multiple of the unit that is an adjoint times its matrix is at least nought. -/
theorem on_the_complex_matrices_a_real_multiple_of_the_unit_that_is_an_adjoint_times_its_matrix_is_at_least_nought
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x : Matrix n n ℂ) (r : ℝ) (h : star x * x = r • (1 : Matrix n n ℂ)) : 0 ≤ r := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have h00 := congrFun (congrFun h i₀) i₀
  have h' := congrArg Complex.re h00
  simp [Matrix.mul_apply, Matrix.star_apply, Complex.mul_re] at h'
  rw [← h']
  exact Finset.sum_nonneg fun k _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- 1. No complex matrix but nought has its adjoint times itself nought. -/
theorem on_the_complex_matrices_no_matrix_but_nought_has_its_adjoint_times_itself_nought
    {n : Type*} [Fintype n] [DecidableEq n]
    (x : Matrix n n ℂ) (h : star x * x = 0) : x = 0 := by
  rw [Matrix.star_eq_conjTranspose] at h
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h

/-- 2. The one-arm turn applied twice is the turn applied twice on the first arm and the unit on the
second. -/
theorem the_one_arm_turn_applied_twice_is_the_turn_applied_twice_on_its_arm
    {A : Type*} [Ring A] (u q₁ q₂ : A) (hc : ∀ a : A, u * a = a * u)
    (h11 : q₁ * q₁ = q₁) (h22 : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0) :
    (u * q₁ + q₂) * (u * q₁ + q₂) = u * u * q₁ + q₂ := by
  have e1 : u * q₁ * (u * q₁) = u * u * q₁ := by
    rw [mul_assoc, ← mul_assoc q₁, ← hc q₁, mul_assoc, h11, ← mul_assoc]
  have e2 : u * q₁ * q₂ = 0 := by rw [mul_assoc, h12, mul_zero]
  have e3 : q₂ * (u * q₁) = 0 := by rw [← mul_assoc, ← hc q₂, mul_assoc, h21, mul_zero]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, h22, add_zero, zero_add]

/-- The first way's two makings annihilate each other. -/
theorem the_first_ways_two_makings_annihilate_each_other :
    makingM true true * makingM true false = 0 ∧ makingM true false * makingM true true = 0 := by
  constructor <;>
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [makingM, firstM, sideM, ix, single, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The map that carries the first way's side against the axis to its side with it, and the makings. -/
theorem the_map_across_the_first_ways_sides_and_the_makings :
    makingM true true * firstM (single 0 1 1) = firstM (single 0 1 1) ∧
      makingM true false * firstM (single 0 1 1) = 0 ∧
      firstM (single 0 1 1) * makingM true false = firstM (single 0 1 1) ∧
      firstM (single 0 1 1) * makingM true true = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [makingM, firstM, sideM, ix, single, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- 3. In the world of record under the tube form, at every place, every hypothesis of the theorem of 07:11
holds, with the world's own words as the generating set and the first way's makings as the arms. -/
theorem in_the_world_of_record_under_the_tube_form_every_hypothesis_holds_at_every_place (p : V3) :
    ∃ (Ω : Set (Matrix Ix Ix ℂ → ℝ)),
      (∀ a b : Matrix Ix Ix ℂ, (∀ ω ∈ Ω, ω a = ω b) → a = b) ∧
      Algebra.adjoin ℝ (atAPlaceTubeWords p) = ⊤ ∧
      star quarterM * quarterM = 1 ∧ quarterM * star quarterM = 1 ∧
      makingM true true + makingM true false = 1 ∧
      makingM true true * makingM true true = makingM true true ∧
      makingM true false * makingM true false = makingM true false ∧
      makingM true true * makingM true false = 0 ∧ makingM true false * makingM true true = 0 ∧
      (∀ ω ∈ Ω, ∀ e ∈ atAPlaceTubeWords p, ω (star quarterM * e * quarterM) = ω e) ∧
      (∃ ω ∈ Ω, ∃ e : Matrix Ix Ix ℂ,
        ω (star ((quarterM * makingM true true + makingM true false) *
              (quarterM * makingM true true + makingM true false)) * e *
            ((quarterM * makingM true true + makingM true false) *
              (quarterM * makingM true true + makingM true false))) ≠ ω e) := by
  have hstar : star quarterM = -quarterM := by
    rw [APFSib.Clause21.quarterM_eq, star_smul, star_one]
    simp
  have hconj : ∀ e : Matrix Ix Ix ℂ, star quarterM * e * quarterM = e := by
    intro e
    rw [hstar, neg_mul, neg_mul, (APFSib.Clause21.quarterM_commutes e).eq, mul_assoc,
      APFSib.Clause21.quarterM_sq, mul_neg, mul_one, neg_neg]
  have hQ := APFSib.Place.a_ways_two_makings_add_to_the_identity true
  have h11 := APFSib.Place.a_making_is_idempotent true true
  have h22 := APFSib.Place.a_making_is_idempotent true false
  obtain ⟨h12, h21⟩ := the_first_ways_two_makings_annihilate_each_other
  refine ⟨{ω | ∃ i j, ω = fun a => (a i j).re} ∪ {ω | ∃ i j, ω = fun a => (a i j).im}, ?_,
    under_the_tube_form_at_every_place_the_worlds_words_generate_every_complex_map_of_the_joint_with_no_quarter_turn p,
    ?_, ?_, hQ, h11, h22, h12, h21, ?_, ?_⟩
  · intro a b h
    ext i j
    apply Complex.ext
    · exact h _ (Or.inl ⟨i, j, rfl⟩)
    · exact h _ (Or.inr ⟨i, j, rfl⟩)
  · rw [hstar, neg_mul, APFSib.Clause21.quarterM_sq, neg_neg]
  · rw [hstar, mul_neg, APFSib.Clause21.quarterM_sq, neg_neg]
  · intro ω _ e _
    rw [hconj e]
  · obtain ⟨w1, w2, w3, w4⟩ := the_map_across_the_first_ways_sides_and_the_makings
    have hx : (quarterM * makingM true true + makingM true false) *
        (quarterM * makingM true true + makingM true false) = -makingM true true + makingM true false := by
      rw [the_one_arm_turn_applied_twice_is_the_turn_applied_twice_on_its_arm quarterM _ _
        (fun a => (APFSib.Clause21.quarterM_commutes a).eq) h11 h22 h12 h21,
        APFSib.Clause21.quarterM_sq, neg_one_mul]
    have hsd : star (-makingM true true + makingM true false) = -makingM true true + makingM true false := by
      rw [star_add, star_neg, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
        APFSib.Place.a_making_is_its_own_adjoint, APFSib.Place.a_making_is_its_own_adjoint]
    have hd : (-makingM true true + makingM true false) * firstM (single 0 1 1) *
        (-makingM true true + makingM true false) = -firstM (single 0 1 1) := by
      rw [add_mul, neg_mul, w1, w2, add_zero, mul_add, mul_neg, neg_mul, w4, neg_mul, w3, neg_zero, neg_zero,
        zero_add]
    refine ⟨fun a => (a (0, 0) (1, 0)).re, Or.inl ⟨(0, 0), (1, 0), rfl⟩, firstM (single 0 1 1), ?_⟩
    rw [hx, hsd, hd]
    simp [firstM, single]
    norm_num

/-- 4. So the theorem of 07:11 gives, for the world of record at every place, a central element squaring to
minus one. -/
theorem in_the_world_of_record_under_the_tube_form_complex_from_phases_gives_a_central_square_root_of_minus_one
    (p : V3) : APFSib.K3Cut.HasCentralSquareRootOfMinusOne (Matrix Ix Ix ℂ) := by
  obtain ⟨Ω, hsep, hgen, hu, hu', hQ, h11, h22, h12, h21, h1, h3⟩ :=
    in_the_world_of_record_under_the_tube_form_every_hypothesis_holds_at_every_place p
  exact APFSib.ComplexFromPhases.a_turn_no_reading_sees_on_the_whole_and_some_reading_sees_twice_on_one_arm_makes_the_algebra_complex
    Ω (atAPlaceTubeWords p) hsep hgen
    on_the_complex_matrices_a_self_adjoint_matrix_that_commutes_with_every_matrix_is_a_real_multiple_of_the_unit
    on_the_complex_matrices_a_real_multiple_of_the_unit_that_is_an_adjoint_times_its_matrix_is_at_least_nought
    on_the_complex_matrices_no_matrix_but_nought_has_its_adjoint_times_itself_nought
    quarterM (makingM true true) (makingM true false) hu hu' hQ h11 h22 h12 h21 h1 h3

end APFSib.ComplexFromPhasesAtAPlace
