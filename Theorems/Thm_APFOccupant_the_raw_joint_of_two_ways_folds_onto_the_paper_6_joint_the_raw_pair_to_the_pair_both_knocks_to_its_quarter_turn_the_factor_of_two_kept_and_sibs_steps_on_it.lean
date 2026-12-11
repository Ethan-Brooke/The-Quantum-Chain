/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it
title: The raw joint of two two-heading ways folds onto the Paper 6 joint: the raw pair folds to the pair, both ways'
 knocks fold to the joint's quarter turn, the fold has a section with no division, the factor of two is kept on the
 agreeing records, a joint of nonzero determinant is no pair, and Sib's steps act on one way of the joint
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. See the definition node. The author to this seat, 2026-12-09 15:55 Pacific: "yes and yes".
 Auditor 023 (the builder's part: "carry the integer correction into your two-ring/four-component test"). The Paper 6
 joint and its theorems (19 November): pairOf, jquarter, actFirst, actSecond, an_operation_on_the_first_way_acts_on_a_pair,
 operations_on_the_two_ways_commute. Seeker 082 (fold82 and fourEntries82, the same fold one block at a time).
status: PROVED.
statement: in words. A raw joint of two ways' numbers is four of Sib's blocks, sixteen whole coordinates.
 1. The integer fold of the raw pair of two ways' numbers is their Paper 6 pair: fold4 (raw4 a b) = pairOf a b.
 2. On every raw joint, the first way's knock and the second way's knock both fold to the joint's common quarter turn.
 3. The fold has a section with no division: fold4 (section4 J) = J for every joint J.
 4. On the raw joint the two ways' knocks are different maps.
 5. On a raw joint that agrees in every block, the fold is twice a joint: every coordinate is even.
 6. So no agreeing raw joint folds to the pair of the unit ways (whose first coordinate is 1).
 7. A pair has determinant nought.
 8. A joint of nonzero determinant is no pair, and no fold of a raw pair.
 9. Sib's steps are Paper 6 operations on a way: knocking heading 0 alone (kA, kB), turning the headings (tA, tB),
    heading 0 knocked twice (zA, zB); the common quarter turn is the common knock.
 10. On a pair, Sib's step on the first way is the pair with the step done to the first number; likewise the second.
 11. On every joint, heading 0 knocked twice and the turn of the headings, both on the first way, anticommute; the
     same on the second way; and a step on the first way commutes with a step on the second.
 12. The original first pair record (rawJoint, the product held at the start of the first pair record) is the fold
     of the raw pair of its two factors, read once, not doubled; that raw pair does not agree in every block; and
     the product has determinant nought.
 13. On the raw pair, each way's raw knock is the raw pair with the common quarter turn done to that way's
     number.
note: What it settles. The factor of two (Auditor 022, 023): the balanced joint is the fold of the whole raw joint
 with the original pair map (1), not Sib's agreeing records followed by the same fold, on which it reads twice (5, 6).
 No division or normalizer is used (3). Both ways' knocks give one i on the folded joint (2). With 11, the folded
 joint carries the quantum form's arrangement at rank four: each way's own steps need not commute, while the two
 ways' steps do. With 12, the original first pair record is, as a representation, the fold of the raw pair of its
 two supplied factors (Seeker 083: a44 and b44, rawJoint at the start), read once. This compares representations;
 it derives no physical pairing from the supplied pairOf (Auditor 023, 024). What it does not settle. That the two
 supplied factors are the occupant's own held rings, and that the pair map's two partial maps are crossings under
 record 143 (Seeker 083: "the bridge from two individually held rings to those supplied two ways and their
 identification as record-143 crossings remains open"). After the first service the retained joint's one i is the
 installed coupled knock (Seeker 081, oneI81, eachCell81); the binding to that instance is in the builder's
 candidate-tree check of pass 495, on the Seeker's rebuilt chain. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheRawJointOfTwoTwoHeadingWaysOverTheWholeNumbersItsIntegerFoldOntoThePaper6JointASectionTheTwoWaysKnocksAndTheDeterminant
import Theorems.Thm_APFOccupant_two_occupants_at_a_joint_built_over_whole_numbers_carry_two_knocks_where_the_knock_is_the_same_knock_at_the_joint_one_gaussian_number_remains
import Theorems.Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5
import Definitions.Def_APFSeeker_TheWritersFirstWriteAfterTheCommonFlightTheInletsPacketTheNativePreparationFromTheTwoModulatorsAndTheRawScoreFromSeekersTree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFOccupant.RankFour

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants

/-- **1. The integer fold of the raw pair is the Paper 6 pair.** -/
theorem the_fold_of_the_raw_pair_is_the_paper_6_pair (a b : Num4) : fold4 (raw4 a b) = pairOf a b := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [fold4, raw4, fold, rawOf, numOf, top, bottom, pairOf, cmul] <;> ring

theorem fold_knockA (x : Joint) : fold (knockA x) = ⟨0, 1⟩ * fold x := by
  ext <;> simp [fold, knockA] <;> ring

theorem fold_knockB (x : Joint) : fold (knockB x) = ⟨0, 1⟩ * fold x := by
  ext <;> simp [fold, knockB] <;> ring

/-- **2. Both ways' knocks fold to the joint's common quarter turn.** -/
theorem both_ways_knocks_fold_to_the_joints_quarter_turn (R : Raw4) :
    fold4 (knockFirst R) = jquarter (fold4 R) ∧ fold4 (knockSecond R) = jquarter (fold4 R) := by
  refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp [fold4, knockFirst, knockSecond, fold_knockA, fold_knockB, numOf, jquarter, quarter]

/-- **3. The fold has a section, with no division.** -/
theorem the_fold_has_a_section_with_no_division (J : Joint2) : fold4 (section4 J) = J := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [fold4, section4, sec, fold, numOf, top, bottom]

/-- **4. On the raw joint the two ways' knocks are different maps.** -/
theorem the_two_ways_raw_knocks_differ : knockFirst ≠ knockSecond := by
  intro h
  have := congrArg (fun R => R.b00.c) (congrFun h ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩)
  simp [knockFirst, knockSecond, knockA, knockB] at this

theorem fold_of_an_agreeing_block (x : Joint) (h : knockA x = knockB x) :
    fold x = ⟨2 * x.a, 2 * x.b⟩ := by
  obtain ⟨hc, hd⟩ := (where_the_knocks_agree x).1 h
  ext <;> simp [fold, hc, hd] <;> ring

/-- **5. On a raw joint that agrees in every block, the fold is twice a joint.** -/
theorem on_an_agreeing_raw_joint_the_fold_is_twice_a_joint (R : Raw4) (h : agrees R) :
    ∃ J : Joint2, fold4 R = jadd J J := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨(⟨R.b00.a, R.b00.b, R.b01.a, R.b01.b⟩, ⟨R.b10.a, R.b10.b, R.b11.a, R.b11.b⟩), ?_⟩
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [fold4, numOf, jadd, nadd, fold_of_an_agreeing_block _ h0, fold_of_an_agreeing_block _ h1,
      fold_of_an_agreeing_block _ h2, fold_of_an_agreeing_block _ h3] <;> ring

/-- **6. No agreeing raw joint folds to the pair of the unit ways.** -/
theorem no_agreeing_raw_joint_folds_to_the_pair_of_the_unit_ways :
    ¬ ∃ R : Raw4, agrees R ∧ fold4 R = pairOf ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ := by
  rintro ⟨R, h, e⟩
  obtain ⟨J, hJ⟩ := on_an_agreeing_raw_joint_the_fold_is_twice_a_joint R h
  have := congrArg (fun K : Joint2 => K.1.r) (hJ.symm.trans e)
  simp [jadd, nadd, pairOf, cmul] at this
  omega

/-- **7. A pair has determinant nought.** -/
theorem a_pair_has_determinant_nought (a b : Num4) : jdet (pairOf a b) = 0 := by
  ext <;> simp [jdet, top, bottom, pairOf, cmul] <;> ring

/-- **8. A joint of nonzero determinant is no pair, and no fold of a raw pair.** -/
theorem a_joint_of_nonzero_determinant_is_no_pair (J : Joint2) (h : jdet J ≠ 0) (a b : Num4) :
    J ≠ pairOf a b ∧ J ≠ fold4 (raw4 a b) := by
  have p : J ≠ pairOf a b := fun e => h (by rw [e]; exact a_pair_has_determinant_nought a b)
  exact ⟨p, by rw [the_fold_of_the_raw_pair_is_the_paper_6_pair]; exact p⟩

/-- **9. Sib's steps are Paper 6 operations on a way.** -/
theorem sibs_steps_are_paper_6_operations (x : APFOccupant.TwoRings.Two) :
    opOn kA kB (ofTwo x) = ofTwo (APFOccupant.TwoRings.knock0 x) ∧
    opOn tA tB (ofTwo x) = ofTwo (APFOccupant.TwoRings.turnHeadings x) ∧
    opOn zA zB (ofTwo x) = ofTwo (APFOccupant.TwoRings.knock0 (APFOccupant.TwoRings.knock0 x)) ∧
    quarter (ofTwo x) = ofTwo (APFOccupant.TwoRings.knockAll x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [opOn, nadd, cmul, kA, kB, tA, tB, zA, zB, ofTwo, numOf, quarter, APFOccupant.TwoRings.knock0,
      APFOccupant.TwoRings.turnHeadings, APFOccupant.TwoRings.knockAll, APFOccupant.TwoRings.iG]

/-- **10. On a pair, Sib's step on one way is the pair with the step done to that way's number.** -/
theorem sibs_step_on_one_way_of_a_pair (x : APFOccupant.TwoRings.Two) (b : Num4) :
    actFirst kA kB (pairOf (ofTwo x) b) = pairOf (ofTwo (APFOccupant.TwoRings.knock0 x)) b ∧
    actFirst tA tB (pairOf (ofTwo x) b) = pairOf (ofTwo (APFOccupant.TwoRings.turnHeadings x)) b ∧
    actSecond kA kB (pairOf b (ofTwo x)) = pairOf b (ofTwo (APFOccupant.TwoRings.knock0 x)) ∧
    actSecond tA tB (pairOf b (ofTwo x)) = pairOf b (ofTwo (APFOccupant.TwoRings.turnHeadings x)) := by
  obtain ⟨k, t, -, -⟩ := sibs_steps_are_paper_6_operations x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [an_operation_on_the_first_way_acts_on_a_pair, k]
  · rw [an_operation_on_the_first_way_acts_on_a_pair, t]
  · rw [an_operation_on_the_second_way_acts_on_a_pair, k]
  · rw [an_operation_on_the_second_way_acts_on_a_pair, t]

/-- **11. On every joint, one way's two steps anticommute, and a step on one way commutes with a step on the
other.** -/
theorem on_the_joint_one_ways_steps_anticommute_and_the_two_ways_commute (J : Joint2) :
    actFirst zA zB (actFirst tA tB J) = jcmul (-1) 0 (actFirst tA tB (actFirst zA zB J)) ∧
    actSecond zA zB (actSecond tA tB J) = jcmul (-1) 0 (actSecond tA tB (actSecond zA zB J)) ∧
    actFirst zA zB (actSecond tA tB J) = actSecond tA tB (actFirst zA zB J) ∧
    actFirst tA tB (actSecond zA zB J) = actSecond zA zB (actFirst tA tB J) := by
  refine ⟨?_, ?_, operations_on_the_two_ways_commute _ _ _ _ J, operations_on_the_two_ways_commute _ _ _ _ J⟩ <;>
    refine Prod.ext ?_ ?_ <;> ext <;>
    simp [actFirst, actSecond, opOn, jcmul, cmul, nadd, zA, zB, tA, tB]

/-- **12. The original first pair record's product is the fold of the raw pair of its two factors, read once; that
raw pair does not agree in every block; and the product has determinant nought.** -/
theorem the_original_product_is_the_fold_of_its_two_factors_raw_pair (flip : Bool) :
    APFOne.Seeker.FirstPairRecord.rawJoint flip =
      fold4 (raw4 (if flip then ⟨1, 0, 1, 0⟩ else ⟨1, 0, -1, 0⟩) (if flip then ⟨-1, 0, 1, 0⟩ else ⟨1, 0, 1, 0⟩)) ∧
    ¬ agrees (raw4 (if flip then ⟨1, 0, 1, 0⟩ else ⟨1, 0, -1, 0⟩) (if flip then ⟨-1, 0, 1, 0⟩ else ⟨1, 0, 1, 0⟩)) ∧
    jdet (APFOne.Seeker.FirstPairRecord.rawJoint flip) = 0 := by
  cases flip <;> refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (simp only [APFOne.Seeker.FirstPairRecord.rawJoint, Bool.false_eq_true, if_false, if_true];
       exact (the_fold_of_the_raw_pair_is_the_paper_6_pair _ _).symm)
    | (simp only [APFOne.Seeker.FirstPairRecord.rawJoint, Bool.false_eq_true, if_false, if_true];
       exact a_pair_has_determinant_nought _ _)
    | (rintro ⟨h, -, -, -⟩
       have := congrArg Joint.b h
       simp [raw4, rawOf, top, bottom, knockA, knockB] at this)

/-- **13. On the raw pair, each way's raw knock is the raw pair with the common quarter turn done to that way's
number.** -/
theorem each_ways_raw_knock_on_a_raw_pair_turns_that_ways_number (a b : Num4) :
    knockFirst (raw4 a b) = raw4 (quarter a) b ∧ knockSecond (raw4 a b) = raw4 a (quarter b) := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [knockFirst, knockSecond, knockA, knockB, raw4, rawOf, top, bottom, quarter]

end APFOccupant.RankFour
