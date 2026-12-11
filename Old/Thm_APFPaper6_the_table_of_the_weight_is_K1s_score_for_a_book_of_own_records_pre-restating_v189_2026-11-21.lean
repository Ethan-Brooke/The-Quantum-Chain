/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_table_of_the_weight_is_K1s_score_for_a_book_of_own_records
title: The table of the weight is K1's score for the book in which each part has one record of its own at one unit and no record is shared; that book meets K1 by the spine path's own theorem; and where the book breaks the turn's symmetry the turn in place is not a hold
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper5_K1_PartyScore (PartyTo, partyMark, partyScore,
 keepsB) and Thm_APFPaper5_K1_party_score_of_own_record (partyScore_meets_K1_of_own_record), its bundle
 v53, carried into this tree with their bytes unchanged and imported here. Its
 Thm_APFPaper5_K2_hold_as_defined (isHold_keeps_ledger) is imported too, with the five files of its that
 it stands on, carried the same way; of those only the statements used were read. Its
 Def_APFPaper5_K1_Counted was read and is NOT imported. Its Def_APFPaper5_K1_SourcePartyScore was read
 and is carried only because the K2 files stand on it: nothing here is said on source data, which needs
 protocols and the declared cost data, and the grid world has neither. This seat's
 Def_APFPaper5_K1_MarkTable (atomTable, tableForm), Def_APFPaper5_K1_OrderedScore (IsBilinear,
 FaithfulNonnegDiagonal), and the files of pass 83. Paper 5 Supplement v7.33:3037-3041 (K1).
status: PROVED of SUPPLIED data. The book of own records is this seat's. The grid world has no record on
 file. K1 is met at the level of a book of records, not on source data.
consumes_inputs: none.
statement:
 - (in_a_book_with_no_joint_record_a_part_is_party_to_the_records_it_is_listed_against,
   K1s_score_for_a_book_with_no_joint_record_is_read_off_the_listing) for a book with no joint record,
   K1's score of two parts is the total cost of the records both are listed against.
 - (K1s_score_for_the_book_of_own_records_is_the_table_of_the_weight) for the book of own records at one
   unit each, K1's score is the table of the weight.
 - (the_book_of_own_records_meets_K1, the_table_of_the_weight_meets_K1) by the spine path's theorem that
   book's score is bilinear with a faithful diagonal never below nought; so the table of the weight is.
 - (the_turn_in_place_is_a_hold_against_K1s_score_for_the_book_of_own_records) the turn in place is a
   hold against K1's score for that book.
 - (the_turn_in_place_keeps_K1s_ledger_for_the_book_of_own_records,
   the_turn_in_place_keeps_the_ledger_of_the_table_of_the_weight) by the spine path's theorem
   isHold_keeps_ledger the turn in place then keeps K1's ledger: the form, the score through the hold
   with the hold undone on the other end, the two ends reversed, and the cost of every profile.
 - (K1s_score_is_kept_when_the_records_can_be_relabelled_to_follow_the_turn,
   the_turn_in_place_is_a_hold_where_the_records_follow_the_turn) for any book with no joint record: if
   the records can be relabelled, at equal cost, so that the listing follows the turn's rearrangement,
   K1's score is kept and the turn in place is a hold.
 - (where_one_parts_record_costs_more_the_turn_in_place_is_not_a_hold) with the first part's record at
   two units the turn in place is not a hold.
not claimed: that a part of a way's number has a record. That the book of own records is the grid
 world's book. Anything on source data: no protocol, no declared cost, no counted family in the sense of
 the spine path's Def_APFPaper5_K1_Counted. Books with joint records. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_PartsWithoutSides
import Definitions.Def_APFPaper5_K1_PartyScore
import Theorems.Thm_APFPaper5_K1_party_score_of_own_record
import Theorems.Thm_APFPaper6_the_turn_in_place_is_a_hold_as_the_spine_defines_one
import Theorems.Thm_APFPaper5_K2_hold_as_defined

set_option autoImplicit false
open APFPaper5.K1 APFPaper5.K2

namespace APFPaper6.TurnRule3

/-- In a book with no joint record, a part is party to exactly the records it is listed against. -/
theorem in_a_book_with_no_joint_record_a_part_is_party_to_the_records_it_is_listed_against
    (mark : Fin 8 → Fin 8 → Bool) (d a : Fin 8) :
    PartyTo (keepsB mark noJointRecord) d a ↔ mark d a = true := by
  unfold PartyTo
  constructor
  · rintro ⟨S, h1, h2⟩
    simp only [keepsB, noJointRecord, Bool.false_eq_true, if_false, decide_eq_true_eq,
      decide_eq_false_iff_not] at h1 h2
    obtain ⟨i, hi, hm⟩ := h1
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hm
    · exact absurd ⟨i, hi, hm⟩ h2
  · intro h
    refine ⟨∅, ?_, ?_⟩
    · simp [keepsB, noJointRecord, h]
    · simp [keepsB, noJointRecord]

/-- For a book with no joint record, K1's score of two parts is the total cost of the records both are
listed against. -/
theorem K1s_score_for_a_book_with_no_joint_record_is_read_off_the_listing
    (w : Fin 8 → ℝ) (mark : Fin 8 → Fin 8 → Bool) :
    partyScore w (keepsB mark noJointRecord) = atomTable w mark := by
  have h : ∀ d a, partyMark (keepsB mark noJointRecord) d a = mark d a := by
    intro d a
    unfold partyMark
    rw [Bool.eq_iff_iff]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans
      (in_a_book_with_no_joint_record_a_part_is_party_to_the_records_it_is_listed_against mark d a)
  funext i j
  unfold partyScore atomTable
  simp only [h]

/-- For the book of own records at one unit each, K1's score is the table of the weight. -/
theorem K1s_score_for_the_book_of_own_records_is_the_table_of_the_weight :
    partyScore unitCost (keepsB ownRecordMark noJointRecord) = weightTable := by
  rw [K1s_score_for_a_book_with_no_joint_record_is_read_off_the_listing]
  funext i j
  unfold atomTable weightTable
  by_cases hij : i = j
  · subst hij
    simp [ind, unitCost, ownRecordMark]
  · have : ∀ a : Fin 8, unitCost a * (ind (ownRecordMark i a) * ind (ownRecordMark j a)) = 0 := by
      intro a
      by_cases hia : i = a
      · subst hia
        simp [ind, ownRecordMark, Ne.symm hij]
      · simp [ind, ownRecordMark, hia]
    simp [this, hij]

/-- The book of own records meets K1, by the spine path's own theorem: its score is bilinear and has a
faithful diagonal never below nought. -/
theorem the_book_of_own_records_meets_K1 :
    IsBilinear (VP := Fin 8 → ℝ) (VE := Fin 8 → ℝ)
        (tableForm (partyScore unitCost (keepsB ownRecordMark noJointRecord))) ∧
      FaithfulNonnegDiagonal
        (tableForm (partyScore unitCost (keepsB ownRecordMark noJointRecord)))
        (LinearEquiv.refl ℝ (Fin 8 → ℝ)) := by
  refine partyScore_meets_K1_of_own_record unitCost (fun _ => by simp [unitCost]) _ (fun i => ?_)
  refine ⟨i, by simp [unitCost], ?_, ?_⟩
  · exact (in_a_book_with_no_joint_record_a_part_is_party_to_the_records_it_is_listed_against
      ownRecordMark i i).2 (by simp [ownRecordMark])
  · intro j hj
    have h := (in_a_book_with_no_joint_record_a_part_is_party_to_the_records_it_is_listed_against
      ownRecordMark j i).1 hj
    simpa [ownRecordMark] using h

/-- So the table of the weight is a table of the kind K1 asks for. -/
theorem the_table_of_the_weight_meets_K1 :
    IsBilinear (VP := Fin 8 → ℝ) (VE := Fin 8 → ℝ) (tableForm weightTable) ∧
      FaithfulNonnegDiagonal (tableForm weightTable) (LinearEquiv.refl ℝ (Fin 8 → ℝ)) := by
  rw [← K1s_score_for_the_book_of_own_records_is_the_table_of_the_weight]
  exact the_book_of_own_records_meets_K1

/-- The turn in place is a hold against K1's score for the book of own records. -/
theorem the_turn_in_place_is_a_hold_against_K1s_score_for_the_book_of_own_records :
    IsHold sideOfPart (id : Fin 8 → Fin 8) (partyScore unitCost (keepsB ownRecordMark noJointRecord))
      turnSided turnPerm turnFlip := by
  rw [K1s_score_for_the_book_of_own_records_is_the_table_of_the_weight]
  exact the_turn_in_place_is_a_hold_as_defined

/-- By the spine path's own theorem, the turn in place keeps K1's ledger for the book of own records: K1's
form is kept; the score through the hold is K1's form with the hold undone on the other end; reversing
the two ends with the hold undone gives the same score; the cost of what the hold makes of a profile is
never below nought, and nought only for the profile of noughts. -/
theorem the_turn_in_place_keeps_K1s_ledger_for_the_book_of_own_records :
    HoldKeepsLedger (partyScore unitCost (keepsB ownRecordMark noJointRecord)) turnPerm := by
  refine isHold_keeps_ledger sideOfPart (id : Fin 8 → Fin 8) _ ?_ the_book_of_own_records_meets_K1.2
    turnSided turnPerm turnFlip
    the_turn_in_place_is_a_hold_against_K1s_score_for_the_book_of_own_records
  rw [K1s_score_for_the_book_of_own_records_is_the_table_of_the_weight]
  intro i j
  simp [weightTable, eq_comm]

/-- The same, said of the table of the weight. -/
theorem the_turn_in_place_keeps_the_ledger_of_the_table_of_the_weight :
    HoldKeepsLedger weightTable turnPerm := by
  rw [← K1s_score_for_the_book_of_own_records_is_the_table_of_the_weight]
  exact the_turn_in_place_keeps_K1s_ledger_for_the_book_of_own_records

/-- For any book with no joint record: if the records can be relabelled, at equal cost, so that the
listing follows the turn's rearrangement, K1's score is kept. -/
theorem K1s_score_is_kept_when_the_records_can_be_relabelled_to_follow_the_turn
    (w : Fin 8 → ℝ) (mark : Fin 8 → Fin 8 → Bool) (tau : Equiv.Perm (Fin 8))
    (hw : ∀ a, w (tau a) = w a) (hm : ∀ i a, mark (turnPerm i) (tau a) = mark i a) :
    KeepsTable (partyScore w (keepsB mark noJointRecord)) (turnPerm : Fin 8 → Fin 8) := by
  rw [K1s_score_for_a_book_with_no_joint_record_is_read_off_the_listing]
  intro a b
  unfold atomTable
  rw [← Equiv.sum_comp tau]
  simp only [hw, hm]

/-- And then the turn in place is a hold against it. -/
theorem the_turn_in_place_is_a_hold_where_the_records_follow_the_turn
    (w : Fin 8 → ℝ) (mark : Fin 8 → Fin 8 → Bool) (tau : Equiv.Perm (Fin 8))
    (hw : ∀ a, w (tau a) = w a) (hm : ∀ i a, mark (turnPerm i) (tau a) = mark i a) :
    IsHold sideOfPart (id : Fin 8 → Fin 8) (partyScore w (keepsB mark noJointRecord)) turnSided turnPerm
      turnFlip :=
  ⟨the_turn_in_place_rearranges_the_sides,
    K1s_score_is_kept_when_the_records_can_be_relabelled_to_follow_the_turn w mark tau hw hm⟩

/-- With the first part's record at two units, the turn in place is not a hold. -/
theorem where_one_parts_record_costs_more_the_turn_in_place_is_not_a_hold :
    ¬ IsHold sideOfPart (id : Fin 8 → Fin 8) (partyScore unevenCost (keepsB ownRecordMark noJointRecord))
      turnSided turnPerm turnFlip := by
  intro h
  have hk := h.2 0 0
  rw [K1s_score_for_a_book_with_no_joint_record_is_read_off_the_listing] at hk
  simp [atomTable, ind, unevenCost, ownRecordMark, turnPerm, Fin.sum_univ_eight] at hk

end APFPaper6.TurnRule3
