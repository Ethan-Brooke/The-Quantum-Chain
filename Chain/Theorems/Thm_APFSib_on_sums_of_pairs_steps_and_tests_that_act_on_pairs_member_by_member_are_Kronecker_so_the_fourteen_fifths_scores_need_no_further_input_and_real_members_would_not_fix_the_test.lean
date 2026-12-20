/-
APF Foundation Ledger — private research, Sib
name: APFSib_on_sums_of_pairs_steps_and_tests_that_act_on_pairs_member_by_member_are_Kronecker_so_the_fourteen_fifths_scores_need_no_further_input_and_real_members_would_not_fix_the_test
title: On sums of pairs, steps and tests that act on pairs member by member are Kronecker products; so the fourteen-fifths scores need no further input; real members would not fix the test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 11:35). Builder 544 (b) and 545 (the far end's item (v), composites: locality
 supplied, not derived). The sums-of-pairs packet (Closet 50240d3) and the held-meeting packet (Closet c62f8ea).
status: theorems on supplied definitions and on the two packets named.
statement:
 1. Every joint is a sum of four pairs.
 2. A Kronecker B acts on a pair member by member.
 3. A step on pairs, additive and acting on every pair member by member by A and B, is A Kronecker B on every
    joint. With B the unit: a step of the first member alone is A Kronecker the unit.
 4. Two matrices on a member that every complex member reads alike are equal.
 5. A test on pairs, reading on every pair as A read on the first member times B read on the second, is A Kronecker
    B. With B the unit: a test of the first member alone is A Kronecker the unit.
 6. So any four joint tests that read on pairs as the members' settings give the two-lit joint the score 14/5, and
    any four that read on pairs as the turned settings give the met joint the score 14/5.
 7. Control: on members whose rings hold real numbers, Y Kronecker Y reads nought on every pair though it is not
    nought; so A Kronecker the unit and A Kronecker the unit plus Y Kronecker Y read alike on every real pair.
note: So the far end's item (v), as Sib 622 and 623 used it, comes from three things. The joint is pairs and sums
 of pairs (this seat's reading of P10 ring by ring). A step acts on a sum by acting on each pair, that is,
 additively; for steps this is the one further atom, the linearity atom that also sits under Call 7's step and P6,
 and it is not derived here. A test, read on a pair, is the product of the members' readings (two members side by
 side, each tested by its own test); the members hold complex (two-part) numbers, and from these alone the test's
 reading on every joint, the entangled ones too, is fixed. The control shows the complex numbers do work there:
 with real members a joint test is not fixed by its readings on pairs. Not touched here: a weight read as a
 probability, the four settings executed natively, and a native meeting of two reference-prepared receivers. No
 count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_StepsAndTestsOfTheTwoMembersOnPairsTheFirstMembersViewOfAJointTestAndRealMembers
import Theorems.Thm_APFSib_joined_by_pairs_and_sums_of_pairs_two_members_of_two_rings_have_a_joint_that_is_no_mixture_of_pairs_it_scores_fourteen_fifths_where_every_mixture_of_pairs_scores_at_most_two
import Theorems.Thm_APFSib_the_held_meeting_of_two_flat_members_is_a_hold_that_leaves_a_joint_no_mixture_of_pairs_reads_as_the_two_lit_joint_turned_on_one_member_scoring_fourteen_fifths

set_option autoImplicit false

namespace APFSib.Locality

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting
open scoped Kronecker

/-- 1. Every joint is a sum of four pairs. -/
theorem every_joint_is_a_sum_of_four_pairs (v : J → ℂ) :
    v = ∑ p : J, pair (v p • Pi.single p.1 1) (Pi.single p.2 1) := by
  funext q; rcases q with ⟨a, b⟩
  simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pair, Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp

/-- 2. A Kronecker B acts on a pair member by member. -/
theorem Kronecker_acts_on_a_pair_member_by_member (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    (A ⊗ₖ B) *ᵥ pair x y = pair (A *ᵥ x) (B *ᵥ y) := by
  funext p; rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply, pair] <;> ring

/-- 3. A step on pairs is A Kronecker B. -/
theorem a_step_on_pairs_is_Kronecker (F : (J → ℂ) →+ (J → ℂ)) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : StepOnPairs F A B) (v : J → ℂ) : F v = (A ⊗ₖ B) *ᵥ v := by
  rw [every_joint_is_a_sum_of_four_pairs v, map_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h, Kronecker_acts_on_a_pair_member_by_member]

/-- 3. A step of the first member alone is A Kronecker the unit. -/
theorem a_step_of_the_first_member_alone_is_Kronecker_with_the_unit (F : (J → ℂ) →+ (J → ℂ))
    (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ x y : Fin 2 → ℂ, F (pair x y) = pair (A *ᵥ x) y) (v : J → ℂ) :
    F v = (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v :=
  a_step_on_pairs_is_Kronecker F A 1 (fun x y => by rw [one_mulVec]; exact h x y) v

/-- 4. Two matrices that every member reads alike are equal. -/
theorem two_matrices_every_member_reads_alike_are_equal (N N' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ x : Fin 2 → ℂ, star x ⬝ᵥ (N *ᵥ x) = star x ⬝ᵥ (N' *ᵥ x)) : N = N' := by
  have h00 := h ![1, 0]
  have h11 := h ![0, 1]
  have hS := h ![1, 1]
  have hI := h ![1, I]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at h00 h11 hS hI
  ext i j; fin_cases i <;> fin_cases j
  · simpa using h00
  · show N 0 1 = N' 0 1
    linear_combination (1/2 : ℂ) * hS + (-I/2) * hI - (1/2 - I/2) * h00 - (1/2 - I/2) * h11
      + ((1/2) * (N 0 1 - N' 0 1) - (1/2) * (N 1 0 - N' 1 0) - (I/2) * (N 1 1 - N' 1 1)) * Complex.I_sq
  · show N 1 0 = N' 1 0
    linear_combination (1/2 : ℂ) * hS + (I/2) * hI - (1/2 + I/2) * h00 - (1/2 + I/2) * h11
      + ((-1/2) * (N 0 1 - N' 0 1) + (1/2) * (N 1 0 - N' 1 0) + (I/2) * (N 1 1 - N' 1 1)) * Complex.I_sq
  · simpa using h11

/-- 4. A joint test read on a pair is the first member's view, read on the first member. -/
theorem a_test_read_on_a_pair_is_the_first_members_view (E : Matrix J J ℂ) (x y : Fin 2 → ℂ) :
    jread (pair x y) E = star x ⬝ᵥ (seenBy E y *ᵥ x) := by
  simp only [jread, seenBy, pair, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, of_apply,
    Pi.star_apply, star_mul']
  ring

/-- 5. A test on pairs is A Kronecker B. -/
theorem a_test_on_pairs_is_Kronecker (E : Matrix J J ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : TestOnPairs E A B) : E = A ⊗ₖ B := by
  have view : ∀ y : Fin 2 → ℂ, seenBy E y = (star y ⬝ᵥ (B *ᵥ y)) • A := by
    intro y
    apply two_matrices_every_member_reads_alike_are_equal
    intro x
    rw [← a_test_read_on_a_pair_is_the_first_members_view, h x y]
    simp only [lread, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  ext ⟨i, j⟩ ⟨k, l⟩
  have entry : (Matrix.of fun j l => E (i, j) (k, l)) = A i k • B := by
    apply two_matrices_every_member_reads_alike_are_equal
    intro y
    have e := congrFun (congrFun (view y) i) k
    simp only [seenBy, of_apply, Matrix.smul_apply, smul_eq_mul] at e
    have l1 : star y ⬝ᵥ ((Matrix.of fun j l => E (i, j) (k, l)) *ᵥ y)
        = ∑ j, ∑ l, star (y j) * E (i, j) (k, l) * y l := by
      simp only [dotProduct, mulVec, of_apply, Fin.sum_univ_two, Pi.star_apply]; ring
    have l2 : star y ⬝ᵥ ((A i k • B) *ᵥ y) = (star y ⬝ᵥ (B *ᵥ y)) * A i k := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    rw [l1, l2, e]
  have := congrFun (congrFun entry j) l
  simpa [kroneckerMap_apply] using this

/-- 5. A test of the first member alone is A Kronecker the unit. -/
theorem a_test_of_the_first_member_alone_is_Kronecker_with_the_unit (E : Matrix J J ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ x y : Fin 2 → ℂ, jread (pair x y) E = lread x A * (star y ⬝ᵥ y)) :
    E = A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  a_test_on_pairs_is_Kronecker E A 1 (fun x y => by rw [h x y]; simp only [lread, one_mulVec])

/-- 6. Any four joint tests that read on pairs as the members' settings give the two-lit joint 14/5. -/
theorem so_any_joint_tests_reading_on_pairs_as_the_settings_give_the_two_lit_joint_fourteen_fifths
    (E00 E01 E10 E11 : Matrix J J ℂ) (h00 : TestOnPairs E00 Zm B0) (h01 : TestOnPairs E01 Zm B1)
    (h10 : TestOnPairs E10 Xm B0) (h11 : TestOnPairs E11 Xm B1) :
    (jread bell E00 + jread bell E01 + jread bell E10 - jread bell E11).re = 14 / 5 := by
  rw [a_test_on_pairs_is_Kronecker E00 _ _ h00, a_test_on_pairs_is_Kronecker E01 _ _ h01,
    a_test_on_pairs_is_Kronecker E10 _ _ h10, a_test_on_pairs_is_Kronecker E11 _ _ h11]
  exact the_two_lit_joint_scores_fourteen_fifths

/-- 6. Any four joint tests that read on pairs as the turned settings give the met joint 14/5. -/
theorem so_any_joint_tests_reading_on_pairs_as_the_turned_settings_give_the_met_joint_fourteen_fifths
    (E00 E01 E10 E11 : Matrix J J ℂ) (h00 : TestOnPairs E00 Zm C0) (h01 : TestOnPairs E01 Zm C1)
    (h10 : TestOnPairs E10 Xm C0) (h11 : TestOnPairs E11 Xm C1) :
    (jread met E00 + jread met E01 + jread met E10 - jread met E11).re = 14 / 5 := by
  rw [a_test_on_pairs_is_Kronecker E00 _ _ h00, a_test_on_pairs_is_Kronecker E01 _ _ h01,
    a_test_on_pairs_is_Kronecker E10 _ _ h10, a_test_on_pairs_is_Kronecker E11 _ _ h11]
  exact the_met_joint_scores_fourteen_fifths

/-- 7. On real members, Y Kronecker Y reads nought on every pair. -/
theorem on_real_members_Y_Kronecker_Y_reads_nought_on_every_pair (a b : Fin 2 → ℝ) :
    jread (pair (realMember a) (realMember b)) (Ym ⊗ₖ Ym) = 0 := by
  rw [on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings]
  have hz : ∀ c : Fin 2 → ℝ, lread (realMember c) Ym = 0 := by
    intro c
    simp [lread, realMember, Ym, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hz a, zero_mul]

/-- 7. Yet Y Kronecker Y is not nought. -/
theorem Y_Kronecker_Y_is_not_nought : Ym ⊗ₖ Ym ≠ 0 := by
  intro h
  have := congrFun (congrFun h (0, 0)) (1, 1)
  simp [Ym, kroneckerMap_apply] at this

/-- 7. So on real members a joint test is not fixed by its readings on pairs. -/
theorem so_on_real_members_a_joint_test_is_not_fixed_by_its_readings_on_pairs
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ a b : Fin 2 → ℝ, jread (pair (realMember a) (realMember b)) (A ⊗ₖ 1 + Ym ⊗ₖ Ym)
      = jread (pair (realMember a) (realMember b)) (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    A ⊗ₖ 1 + Ym ⊗ₖ Ym ≠ A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun a b => ?_, fun h => Y_Kronecker_Y_is_not_nought (by simpa using h)⟩
  have e : ∀ (v : J → ℂ) (M N : Matrix J J ℂ), jread v (M + N) = jread v M + jread v N := by
    intro v M N; simp [jread, add_mulVec, dotProduct_add]
  rw [e, on_real_members_Y_Kronecker_Y_reads_nought_on_every_pair, add_zero]

end APFSib.Locality
