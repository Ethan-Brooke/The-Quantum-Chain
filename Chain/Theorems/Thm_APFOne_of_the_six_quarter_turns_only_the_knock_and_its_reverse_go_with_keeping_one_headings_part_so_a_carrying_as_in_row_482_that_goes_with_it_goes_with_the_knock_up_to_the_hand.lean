/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_of_the_six_quarter_turns_only_the_knock_and_its_reverse_go_with_keeping_one_headings_part_so_a_carrying_as_in_row_482_that_goes_with_it_goes_with_the_knock_up_to_the_hand
title: Of the six quarter turns, only the knock and its reverse go with keeping one heading's part. So a carrying as in
 row 482 whose common number goes with that keeping goes with the knock, up to the hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:21 Pacific: "pursue the lead, and check on sibs,
 velocity, and motion items. Make sure those are attached to the spine also." A direction; not a ruling. Sib's MSG 232
 (06:20), section 3: the cross-ties file, statement 5, closes the other axes for maps of joints that go with every
 operation; this seat's NOTE 449 left them open for one way's numbers. Row 482 (this seat, 06:10). A making keeps the
 part of a way's number on one heading and drops the other (the world of marks' making; passes 86 and 87).
status: PROVED, of the definitions on file. Premises (a) and (b) of row 482, and premise (c) here, are hypotheses.
statement: in words. A number's two parts on the first heading are r and x; keeping that heading's part sends
 (r, x, y, z) to (r, x, 0, 0).
 1. Of the six whole numbers L with L times L minus one, exactly the knock (0, 1, 0, 0) and its reverse (0, -1, 0, 0)
    go with keeping the first heading's part: L times the kept part is the kept part of L times the number, for
    every number.
 2. So take a carrying with row 482's premises (a) and (b), and (c): its common number L goes with keeping the first
    heading's part. Then either it carries every number to nought, or L is the knock or the knock reversed.
note: What it shows. The quarter turns about the other two axes mix a way's two headings, so they do not go with a
 making; the knock does not mix them. So, read with (c), 13:28 comes down to premises (b) and (c) and the hand.
 Premise (c) is a case of Sib's "goes with every operation": a making is an operation on one way. Both (b) and (c) are
 read by Sib and by this seat as B01 said of a change no continuation sees; that reading is not typed, and whether it
 is on the 39 is the author's. WHAT IT DOES NOT SHOW. That 13:28 is derived. That the hand is fixed. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_carrying_that_takes_the_reverse_to_the_reverse_and_changes_a_knocked_number_by_one_common_number_goes_with_one_of_six_quarter_turns_and_each_of_the_six_is_met

set_option autoImplicit false

namespace APFOne.CarryingAndTheKnock

open APFPaper6.TurnRule3 (Num4 qmul weight turnInPlace)

/-- **1. Of the six, exactly the knock and its reverse go with keeping the first heading's part.** -/
theorem of_the_six_only_the_knock_and_its_reverse_go_with_keeping_the_first_headings_part (L : Num4)
    (hL : qmul L L = ⟨-1, 0, 0, 0⟩) :
    (∀ q : Num4, qmul L ⟨q.r, q.x, 0, 0⟩ = ⟨(qmul L q).r, (qmul L q).x, 0, 0⟩) ↔
      L = ⟨0, 1, 0, 0⟩ ∨ L = ⟨0, -1, 0, 0⟩ := by
  rcases (the_whole_numbers_whose_square_is_minus_one_are_six L).1 hL with h | h | h | h | h | h <;> subst h
  · exact ⟨fun _ => Or.inl rfl, fun _ q => by simp only [qmul]; congr 1 <;> ring⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ q => by simp only [qmul]; congr 1 <;> ring⟩
  all_goals
    refine ⟨fun hk => ?_, fun h => ?_⟩
    · have := hk ⟨1, 0, 0, 0⟩
      simp only [qmul] at this
      revert this
      decide
    · rcases h with h | h <;> simp at h

/-- **2. A carrying as in row 482 whose common number goes with keeping the first heading's part carries every
number to nought, or goes with the knock or with the knock reversed.** -/
theorem a_carrying_whose_common_number_goes_with_keeping_one_headings_part_goes_with_the_knock_up_to_the_hand
    (C : Num4 → Num4) (L : Num4)
    (hrev : ∀ q : Num4, C ⟨-q.r, -q.x, -q.y, -q.z⟩ = ⟨-(C q).r, -(C q).x, -(C q).y, -(C q).z⟩)
    (hL : ∀ q : Num4, C (turnInPlace ⟨0, 1, 0, 0⟩ q) = qmul L (C q))
    (hkeep : ∀ q : Num4, qmul L ⟨q.r, q.x, 0, 0⟩ = ⟨(qmul L q).r, (qmul L q).x, 0, 0⟩) :
    (∀ q, C q = ⟨0, 0, 0, 0⟩) ∨ L = ⟨0, 1, 0, 0⟩ ∨ L = ⟨0, -1, 0, 0⟩ := by
  rcases a_carrying_that_takes_the_reverse_to_the_reverse_and_changes_a_knocked_numbers_carrying_by_one_number
      C L hrev hL with h | h
  · exact Or.inl h
  · exact Or.inr ((of_the_six_only_the_knock_and_its_reverse_go_with_keeping_the_first_headings_part L h).1 hkeep)

end APFOne.CarryingAndTheKnock
