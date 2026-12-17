/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_carrier_identification_closed_on_record_152s_joint_the_shared_turn_is_one_sentence_both_members_knocked_once_is_the_reverse_the_least_and_not_derived
title: The carrier identification closed on record 152's joint: the shared turn is one sentence, both members knocked
 once is the reverse; it is the least such, and it is not derived
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:00 Pacific: "close it", of the carrier identification (Sib's review of 18:58,
 route 1: build the two-occupant joint as records 152 and 155 count it and test which sheet its readings see). The
 ruling of 20 November 00:55 HST ("Yes"; "But we should derive it"): two things at a place hold pairs and sums of
 pairs, with one quarter turn shared, and nothing more. Records 152 and 155: composites at K4 are read by record 152's
 joint reading, joint ways pairing a way of one with a way of the other, counted by the pair. Auditor 194A and 196:
 the shared turn is charged once at pairOf, as the identification of the physical carrier with that pairing.
status: PROVED (standard axioms).
statement: in words. 1. A member's knock turns its number in a pair a quarter. 2. Each member knocked twice is the
 reverse; the two knocks commute; both knocked once, done twice, changes nothing. 3. The score of two pairs is each
 member's overlap multiplied; each member's knock is unseen by the score; the score tells every two joints apart. 4.
 Yet on this joint the two members' knocks are joints the score tells apart, and a joint beside itself with both
 members knocked once reads as nothing through the product but has score 2: no shared turn, and something more. 5.
 Through the product reading the two knocks are one quarter turn and both knocked once is the reverse. 6. The product
 reads nothing exactly on a joint beside itself with both members knocked once. 7. With that sentence as a
 cancellation, the two members share one quarter turn. 8. Any additive cancellation that shares the turn cancels the
 sentence's joints: it is the least. 9. Record 152's joint is exactly two sheets, the product and the conjugate
 product; on the second the knocks are opposite turns; the sentence cancels exactly what the second reads.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore

set_option autoImplicit false

namespace APFSib.JointSheets

open Matrix

/-- 1. Knocking the first member of a pair turns its number a quarter. -/
theorem knocking_the_first_member_of_a_pair (z w : GaussianInt) :
    knockFirst (pairM z w) = pairM (⟨0, 1⟩ * z) w := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [knockFirst, pairM]

/-- 1. Knocking the second member of a pair turns its number a quarter. -/
theorem knocking_the_second_member_of_a_pair (z w : GaussianInt) :
    knockSecond (pairM z w) = pairM z (⟨0, 1⟩ * w) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [knockSecond, pairM]

/-- 2. Each member knocked twice is the joint reversed. -/
theorem each_member_knocked_twice_is_the_reverse (C : JointM) :
    knockFirst (knockFirst C) = -C ∧ knockSecond (knockSecond C) = -C := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [knockFirst, knockSecond]

/-- 2. The two members' knocks commute, and both knocked once, done twice, changes nothing. -/
theorem both_knocked_once_done_twice_changes_nothing (C : JointM) :
    knockFirst (knockSecond C) = knockSecond (knockFirst C) ∧
      knockFirst (knockSecond (knockFirst (knockSecond C))) = C := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [knockFirst, knockSecond]

/-- 3. The pair-by-pair score of two pairs is each member's overlap, multiplied. -/
theorem the_score_of_two_pairs_is_each_members_overlap_multiplied (z w z' w' : GaussianInt) :
    scoreJM (pairM z w) (pairM z' w') = (z.re * z'.re + z.im * z'.im) * (w.re * w'.re + w.im * w'.im) := by
  simp [scoreJM, pairM, Fin.sum_univ_two]; ring

/-- 3. Each member's knock is unseen by the score. -/
theorem each_members_knock_is_unseen_by_the_score (C C' : JointM) :
    scoreJM (knockFirst C) (knockFirst C') = scoreJM C C' ∧
      scoreJM (knockSecond C) (knockSecond C') = scoreJM C C' := by
  constructor <;> simp [scoreJM, knockFirst, knockSecond, Fin.sum_univ_two] <;> ring

/-- 3. The score tells every two joints apart. -/
theorem the_score_tells_every_two_joints_apart (C C' : JointM) (h : ∀ D, scoreJM C D = scoreJM C' D) : C = C' := by
  ext a b
  have := h (Matrix.single a b 1)
  simpa [scoreJM, Matrix.single_apply, Fin.sum_univ_two, ite_and] using this

/-- 4. **No shared turn on record 152's joint.** Each member's knock squares to the reverse and is unseen by the
score, yet knocking the first member of the pair of ones and knocking the second are joints the score tells apart. -/
theorem on_record_152s_joint_the_two_members_turns_differ :
    ∃ D, scoreJM (knockFirst (pairM 1 1)) D ≠ scoreJM (knockSecond (pairM 1 1)) D :=
  ⟨Matrix.single 1 0 1, by simp [scoreJM, knockFirst, knockSecond, pairM, Fin.sum_univ_two,
    Matrix.single_apply]⟩

/-- 4. **And something more.** A joint beside itself with both members knocked once (the pair of ones with the pair
of i's) reads as nothing through the product, but the score tells it from nothing. -/
theorem a_joint_beside_itself_both_knocked_once_is_not_nothing_on_record_152s_joint :
    productReading (pairM 1 1 + pairM ⟨0, 1⟩ ⟨0, 1⟩) = 0 ∧
      scoreJM (pairM 1 1 + pairM ⟨0, 1⟩ ⟨0, 1⟩) (pairM 1 1 + pairM ⟨0, 1⟩ ⟨0, 1⟩) = 2 := by
  constructor
  · ext <;> simp [productReading, pairM]
  · simp [scoreJM, pairM, Fin.sum_univ_two]

/-- 5. The product reading of a pair is the Gaussian product, and it adds. -/
theorem the_product_reading_of_a_pair_is_the_product (z w : GaussianInt) : productReading (pairM z w) = z * w := by
  ext <;> first | (simp [productReading, pairM]; done) | (simp [productReading, pairM]; ring)

/-- 5. The product reading adds. -/
theorem the_product_reading_adds (C C' : JointM) : productReading (C + C') = productReading C + productReading C' := by
  ext <;> simp [productReading] <;> ring

/-- 5. Through the product reading the two members' knocks are one quarter turn, and both knocked once is the
reverse. -/
theorem through_the_product_the_two_knocks_are_one_quarter_turn (C : JointM) :
    productReading (knockFirst C) = ⟨0, 1⟩ * productReading C ∧
      productReading (knockSecond C) = ⟨0, 1⟩ * productReading C ∧
      productReading (knockFirst (knockSecond C)) = -productReading C := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [productReading, knockFirst, knockSecond] <;> ring

/-- 6. **The sentence.** The joints the product reading calls nothing are exactly a joint beside itself with both
members knocked once. -/
theorem the_product_reads_nothing_exactly_on_a_joint_beside_itself_both_knocked_once (C : JointM) :
    productReading C = 0 ↔ ∃ D : JointM, C = D + knockFirst (knockSecond D) := by
  constructor
  · intro h
    have h0 : C 0 0 - C 1 1 = 0 := by simpa [productReading] using congrArg Zsqrtd.re h
    have h1 : C 0 1 + C 1 0 = 0 := by simpa [productReading] using congrArg Zsqrtd.im h
    refine ⟨!![C 0 0, C 0 1; 0, 0], ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [knockFirst, knockSecond] <;> omega
  · rintro ⟨D, rfl⟩
    rw [the_product_reading_adds, (through_the_product_the_two_knocks_are_one_quarter_turn D).2.2, add_neg_cancel]

/-- 7. **The sentence shares the turn.** Cancel a joint beside itself with both members knocked once: then the
first member's knock and the second's differ by such a joint, so they are one change of the joint. -/
theorem with_the_sentence_the_two_members_share_one_quarter_turn (C : JointM) :
    ∃ D : JointM, knockFirst C - knockSecond C = D + knockFirst (knockSecond D) := by
  apply (the_product_reads_nothing_exactly_on_a_joint_beside_itself_both_knocked_once _).1
  have := through_the_product_the_two_knocks_are_one_quarter_turn C
  rw [show knockFirst C - knockSecond C = knockFirst C + -knockSecond C from sub_eq_add_neg _ _,
    the_product_reading_adds]
  have hneg : productReading (-knockSecond C) = -productReading (knockSecond C) := by
    ext <;> simp [productReading] <;> ring
  rw [hneg, this.1, this.2.1, add_neg_cancel]

/-- 8. **And it is the least.** Any additive cancellation under which the two members' knocks are one change of the
joint cancels a joint beside itself with both members knocked once. -/
theorem any_cancellation_that_shares_the_turn_cancels_the_sentence (N : AddSubgroup JointM)
    (h : ∀ C, knockFirst C - knockSecond C ∈ N) (D : JointM) : D + knockFirst (knockSecond D) ∈ N := by
  have e : knockFirst (knockSecond D) - knockSecond (knockSecond D) = D + knockFirst (knockSecond D) := by
    rw [(each_member_knocked_twice_is_the_reverse D).2, sub_neg_eq_add, add_comm]
  rw [← e]
  exact h (knockSecond D)

/-- 9. **The second sheet.** Through the conjugate product the two members' knocks are opposite quarter turns. -/
theorem through_the_conjugate_product_the_two_knocks_are_opposite_quarter_turns (C : JointM) :
    conjReading (knockFirst C) = ⟨0, 1⟩ * conjReading C ∧
      conjReading (knockSecond C) = -(⟨0, 1⟩ * conjReading C) ∧
      conjReading (knockFirst (knockSecond C)) = conjReading C := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [conjReading, knockFirst, knockSecond] <;> ring

/-- 9. The conjugate reading of a pair is the first number times the second's conjugate. -/
theorem the_conjugate_reading_of_a_pair (z w : GaussianInt) : conjReading (pairM z w) = z * star w := by
  ext <;> first | (simp [conjReading, pairM]; done) | (simp [conjReading, pairM]; ring)

/-- 9. **Record 152's joint is exactly the two sheets.** The product and the conjugate product together tell every
two joints apart. -/
theorem the_two_sheets_together_tell_every_two_joints_apart (C C' : JointM)
    (h1 : productReading C = productReading C') (h2 : conjReading C = conjReading C') : C = C' := by
  have a1 := congrArg Zsqrtd.re h1
  have a2 := congrArg Zsqrtd.im h1
  have b1 := congrArg Zsqrtd.re h2
  have b2 := congrArg Zsqrtd.im h2
  simp [productReading, conjReading] at a1 a2 b1 b2
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> omega

/-- 9. A joint beside itself with both members knocked once reads through the conjugate product as twice the joint:
the sentence cancels exactly what the second sheet reads. -/
theorem the_sentence_is_the_second_sheet_made_nothing (D : JointM) :
    conjReading (D + knockFirst (knockSecond D)) = 2 * conjReading D := by
  ext <;> simp [conjReading, knockFirst, knockSecond] <;> ring

end APFSib.JointSheets
