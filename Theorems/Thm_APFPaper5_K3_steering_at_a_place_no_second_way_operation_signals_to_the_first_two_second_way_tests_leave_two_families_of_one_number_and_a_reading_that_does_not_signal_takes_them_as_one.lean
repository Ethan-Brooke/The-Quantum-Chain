/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFPaper5_K3_steering_at_a_place_no_second_way_operation_signals_to_the_first_two_second_way_tests_leave_two_families_of_one_number_and_a_reading_that_does_not_signal_takes_them_as_one
title: Steering at a place. No second-way operation with orthogonal columns of one weight signals to the first
 way; at the antisymmetric joint two second-way tests leave two different first-way families of one number; and
 a first-way reading that does not signal takes them as one object
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, route 2, steps 2a to 2d, on the author's words
 of 13:04: "Type this up as the plan, send to sib and assign work then proceed". A direction; not a ruling.
 Gisin's argument, as read in the builder's REVIEW of 10:52: if two mixtures of one density matrix could be
 told apart, steering would let one side signal to the other. The joint, its operations on the second way and
 its antisymmetric joint are APFPaper6.TwoWays as typed. The turn of the second way onto the next axis is the
 second-way half of APFPaper6.TwoWays.turnBoth.
status: PROVED, of the definitions named, from the named hypotheses of each statement. Statement 7 is a schema:
 its two hypotheses, no signalling and completeness, are named and not shown here.
statement: in words.
 1. The first way's number is the sum of the family's members' numbers.
 2. NO SIGNALLING AT A PLACE: any second-way operation whose columns are orthogonal and of one weight k
    multiplies the first way's number by k and changes it in no other way.
 3. The turn of the second way onto the next axis has orthogonal columns of weight two; so does the
    second-way operation that sends the two parts to their sum and difference.
 4. So turning the second way onto the next axis doubles the first way's number and changes it in no other
    way.
 5. STEERING: at the antisymmetric joint, the second way's side test leaves on the first way the family
    [(1,-1,0,0), (1,1,0,0)]; after the sum-and-difference operation it leaves [(2,0,-2,0), (2,0,2,0)]. The
    numbers agree up to the factor two, and no positive rescaling makes the two families one collection.
 6. So a first-way reading that no second-way choice changes, and that does not see a common positive scale,
    takes the two families [(1,-1,0,0), (1,1,0,0)] and [(1,0,-1,0), (1,0,1,0)], of one number, as one object.
    A reading member by member, as reading (b) of call 48 reads, tells them apart, so it is changed by the
    second way's choice: it signals.
 7. THE GISIN SCHEMA: if, in addition, every two families of one number come, up to positive scales, from one
    joint by the side test before and after a second-way operation of orthogonal columns of one weight
    (completeness), then such a reading takes every two families of one number as one object.
note: Beside the chain, not under it. The two hypotheses of statement 7 carry the weight. No signalling is the
 requirement that the first way's object is not changed by what is done on the second way. Its ground on the
 tree is the two ways' independence (row 472; a record of the rule for one way changes nothing in what the other
 can gain), and statement 2 is its form for the number. Completeness over whole numbers is open: some splits
 of a number may need square roots (the builder's PLAN, step 2e, assigned to Sib). The bridge from the first
 way's number at a place to the ring family's number (step 2f) is not typed. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K3_SteeringAtAPlaceTheFirstWaysNumberOfAJointAndTheFamilyASecondWaySideTestLeavesOnTheFirstWay
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFPaper5.K3.Steering

open APFPaper6.TurnRule3 APFPaper6.TwoWays

/-- **1.** The first way's number is the sum of the family's members' numbers. -/
theorem numFirst_eq_sumN (J : Joint2) : numFirst J = sumN (famFirst J) := by
  simp [numFirst, famFirst, sumN, nadd]

/-- **2. No signalling at a place.** -/
theorem no_second_way_operation_of_orthogonal_columns_of_one_weight_signals_to_the_first_way
    (k : ℤ) (A B : Num4) (h : OrthoCols k A B) (J : Joint2) :
    numFirst (actSecond A B J) = nmul k (numFirst J) := by
  obtain ⟨hA, hB, hre, him⟩ := h
  simp only [weight] at hA hB
  obtain ⟨⟨p1r, p1x, p1y, p1z⟩, ⟨p2r, p2x, p2y, p2z⟩⟩ := J
  obtain ⟨Ar, Ax, Ay, Az⟩ := A
  obtain ⟨Br, Bx, By, Bz⟩ := B
  simp only at hA hB hre him
  simp only [numFirst, nmul, nadd, memberOn, stokes, actSecond, opOn, cmul]
  refine Num4.ext ?_ ?_ ?_ ?_ <;> simp only
  · linear_combination (p1r ^ 2 + p1x ^ 2 + p2r ^ 2 + p2x ^ 2) * hA +
      (p1y ^ 2 + p1z ^ 2 + p2y ^ 2 + p2z ^ 2) * hB +
      (2 * (p1r * p1y + p1x * p1z + p2r * p2y + p2x * p2z)) * hre +
      (2 * (p1r * p1z - p1x * p1y + p2r * p2z - p2x * p2y)) * him
  · linear_combination (p1r ^ 2 + p1x ^ 2 - p2r ^ 2 - p2x ^ 2) * hA +
      (p1y ^ 2 + p1z ^ 2 - p2y ^ 2 - p2z ^ 2) * hB +
      (2 * (p1r * p1y + p1x * p1z - p2r * p2y - p2x * p2z)) * hre +
      (2 * (p1r * p1z - p1x * p1y - p2r * p2z + p2x * p2y)) * him
  · linear_combination (2 * (p1r * p2r + p1x * p2x)) * hA + (2 * (p1y * p2y + p1z * p2z)) * hB +
      (2 * (p1r * p2y + p1x * p2z + p1y * p2r + p1z * p2x)) * hre +
      (2 * (p1r * p2z - p1x * p2y - p1y * p2x + p1z * p2r)) * him
  · linear_combination (-2 * (p1r * p2x - p1x * p2r)) * hA + (-2 * (p1y * p2z - p1z * p2y)) * hB +
      (-2 * (p1r * p2z - p1x * p2y + p1y * p2x - p1z * p2r)) * hre +
      (2 * (p1r * p2y + p1x * p2z - p1y * p2r - p1z * p2x)) * him

/-- **3.** The turn of the second way onto the next axis has orthogonal columns of weight two. -/
theorem the_turn_of_the_second_way_onto_the_next_axis_has_orthogonal_columns_of_weight_two :
    OrthoCols 2 ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [weight]

/-- **3.** So does the operation that sends the second way's two parts to their sum and difference. -/
theorem the_sum_and_difference_on_the_second_way_has_orthogonal_columns_of_weight_two :
    OrthoCols 2 ⟨1, 0, 1, 0⟩ ⟨1, 0, -1, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [weight]

/-- **4.** Turning the second way onto the next axis doubles the first way's number and changes it in no
other way. -/
theorem turning_the_second_way_onto_the_next_axis_doubles_the_first_ways_number (J : Joint2) :
    numFirst (actSecond ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J) = nmul 2 (numFirst J) :=
  no_second_way_operation_of_orthogonal_columns_of_one_weight_signals_to_the_first_way 2 _ _
    the_turn_of_the_second_way_onto_the_next_axis_has_orthogonal_columns_of_weight_two J

/-- **5. Steering at the antisymmetric joint**: the two families the side test leaves, before and after the
sum-and-difference operation on the second way. -/
theorem steering_at_the_antisymmetric_joint :
    famFirst singlet = [⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩] ∧
    famFirst (sumDiff singlet) = [⟨2, 0, -2, 0⟩, ⟨2, 0, 2, 0⟩] ∧
    numFirst (sumDiff singlet) = nmul 2 (numFirst singlet) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [famFirst, numFirst, memberOn, stokes, singlet, sumDiff, actSecond, opOn, cmul, nadd, nmul]

/-- **5.** No positive rescaling makes the two families one collection. -/
theorem no_rescaling_makes_the_two_steered_families_one (m n : ℤ) (hm : 0 < m) :
    ¬ ((famFirst singlet).map (nmul m)).Perm ((famFirst (sumDiff singlet)).map (nmul n)) := by
  obtain ⟨h1, h2, -⟩ := steering_at_the_antisymmetric_joint
  rw [h1, h2]
  intro hp
  have hmem : nmul m ⟨1, -1, 0, 0⟩ ∈ [⟨2, 0, -2, 0⟩, ⟨2, 0, 2, 0⟩].map (nmul n) :=
    hp.subset (by simp)
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, nmul] at hmem
  rcases hmem with h | h <;> · have := congrArg Num4.x h; simp at this; omega

/-- **6.** A first-way reading that no second-way choice changes, and that does not see a common positive
scale, takes the two steered families as one object. -/
theorem a_reading_that_does_not_signal_takes_the_two_steered_families_as_one {O : Type}
    (obj : List Num4 → O)
    (hscale : ∀ (k : ℤ) (F : List Num4), 0 < k → obj (F.map (nmul k)) = obj F)
    (hns : ∀ (k : ℤ) (A B : Num4) (J : Joint2), 0 < k → OrthoCols k A B →
      obj (famFirst (actSecond A B J)) = obj (famFirst J)) :
    obj [⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩] = obj [⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩] := by
  obtain ⟨h1, h2, -⟩ := steering_at_the_antisymmetric_joint
  have e : famFirst (sumDiff singlet) = [⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩].map (nmul 2) := by
    rw [h2]; simp [nmul]
  rw [← hscale 2 [⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩] (by norm_num), ← e, ← h1]
  exact hns 2 _ _ singlet (by norm_num)
    the_sum_and_difference_on_the_second_way_has_orthogonal_columns_of_weight_two

/-- **6.** The two steered families have one number. -/
theorem the_two_steered_families_have_one_number :
    sumN [⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩] = sumN [⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩] := by
  simp [sumN, nadd]

/-- **6.** The reading member by member tells them apart, so it signals. -/
theorem the_reading_member_by_member_tells_the_steered_families_apart :
    ¬ ([⟨1, 0, -1, 0⟩, ⟨1, 0, 1, 0⟩] : List Num4).Perm [⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩] := by
  intro hp
  have hmem : (⟨1, 0, -1, 0⟩ : Num4) ∈ ([⟨1, -1, 0, 0⟩, ⟨1, 1, 0, 0⟩] : List Num4) := hp.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h <;> · have := congrArg Num4.x h; simp at this

/-- **7. The Gisin schema.** -/
theorem the_gisin_schema {O : Type} (obj : List Num4 → O)
    (hscale : ∀ (k : ℤ) (F : List Num4), 0 < k → obj (F.map (nmul k)) = obj F)
    (hns : ∀ (k : ℤ) (A B : Num4) (J : Joint2), 0 < k → OrthoCols k A B →
      obj (famFirst (actSecond A B J)) = obj (famFirst J))
    (hcomplete : ∀ F G : List Num4, sumN F = sumN G →
      ∃ (J : Joint2) (A B : Num4) (k m n : ℤ), 0 < k ∧ 0 < m ∧ 0 < n ∧ OrthoCols k A B ∧
        famFirst J = F.map (nmul m) ∧ famFirst (actSecond A B J) = G.map (nmul n))
    (F G : List Num4) (h : sumN F = sumN G) : obj F = obj G := by
  obtain ⟨J, A, B, k, m, n, hk, hm, hn, hAB, hF, hG⟩ := hcomplete F G h
  rw [← hscale m F hm, ← hF, ← hns k A B J hk hAB, hG, hscale n G hn]

end APFPaper5.K3.Steering
