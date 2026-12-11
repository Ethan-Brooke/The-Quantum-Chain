/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_a_way_of_the_rule_through_one_round_carries_an_eighth_turn_on_or_back_or_crosses_to_the_other_heading_two_rounds_straight_on_are_the_knock_eightfold_and_there_and_back_the_reverse
title: A way of the rule, corner by corner. Through one round a way that keeps its heading carries an eighth
 turn on or back, and a way that comes out on the other heading carries a number on the second heading.
 Two rounds straight on are the knock, eightfold, on that one heading; there and back is the reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 23:13 Pacific: "Take it", to this seat's Next
 line: whether any way of the rule that moves, round one cell or there and back, does the knock to a laid
 field. A direction; not a ruling. Claimed in MSG 170, 23:19.
 ON FILE, named and not repeated. The builder's the_one_axis_table_is_the_corners_onto_the_next_axis,
 November: each entry of the table of one record is a corner number, one and a unit or one less it. His
 three_records_carry_a_ramp_of_a_two_part_number and his six records there and back, November, for ramps.
 This seat's file of 23:09: three records of the table in place are eight times every field. This seat's
 row 437, statement 4: the laid number's product from the far side by a number on its first two parts is
 the product from the near side on both headings along the axis. The builder's row 417, statement 4: on a
 number of the second heading the unit from the near side and from the far side differ. This seat's row
 434: the product by the unit from the far side is a reading of the two rings by other marks. The author's
 ruling of 19 November 05:17: a way once fully round counts as its reverse.
 Searched for and not found on file: three records of the rule for any field, source by source; the product
 of the three corner numbers of a round; a field that is the same everywhere under the field's record.
status: PROVED. Arithmetic on the grid's numbers and the builder's table and field record. No definition is
 added. The sign of a corner is one where the way keeps the sign of its heading across it and minus one
 where it changes it; statement 1 and the first clause of statement 5 hold for any whole numbers in the
 signs' places.
statement: in words.
 1. ONE ROUND, CORNER BY CORNER. The three corner numbers of a round, the later from the near side, multiply
    to the number with parts one and the product of the three signs; the middle sign and the product of the
    other two; the last sign less the product of the first two; the first less the product of the last two.
 2. FOR SIGNS. Where the three signs multiply to one, the way keeps its heading and carries two, and twice
    the middle sign of the unit: an eighth turn on or back, doubled. Where they multiply to minus one, it
    comes out on the other heading and carries a number on the second heading.
 3. THREE RECORDS OF ANY FIELD ONTO THE FORWARD FIRST HEADING, source by source: from the four places one
    step back along the first axis and one step either way along the other two, the forward numbers come
    with one-and-the-unit doubled where the two steps agree and one-less-the-unit doubled where they
    differ, and the backward numbers with numbers on the second heading.
 4. THE SAME ONTO THE BACKWARD FIRST HEADING, from the four places one step on along the first axis.
 5. TWO ROUNDS ALONG ONE WAY. Two eighth turns of middle signs b and c multiply to four less four b c, and
    four b and four c of the unit: the knock eightfold where both are on, eight plain where one is on and
    one back, the knock back eightfold where both are back. A way that comes out on the other heading and
    goes back the way it came carries the reverse, eightfold.
 6. A FIELD THAT IS THE SAME EVERYWHERE. One record of it is the table of one record at every place, and
    six records are sixty-four times it.
note: What it shows. The knock is in the rule's ways one heading at a time: a way that goes straight on
 through two rounds brings its heading's number with the knock, eightfold, from the near side (3, 5). The
 four ways of a round that keep a heading are two eighth turns on and two back; in place they add to the
 plain eight of 23:09. READ WITH ROW 437, statement 4: the forward and the backward headings' straight ways
 bring one near-side number, and on a laid number that is the product from the far side: the first ring
 knocked on and the second knocked back, which row 434 has as a reading by other marks. It is not the
 knock, by row 417, statement 4. So the straight ways together do not knock a laid number.
 WHAT IT DOES NOT SHOW. Six records of a field source by source: sixty-four sources, not typed. That no sum
 of ways at one place and one count of records knocks a laid number; what is typed is the straight ways
 and the whole rule on a field that is the same everywhere. That a link is a part of a way. Which side a
 link's number multiplies from. That the rule on file is the ledger's rule. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_OneAxisRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.AWayOfTheRule

open APFPaper6.TurnRule3

/-- **1. One round, corner by corner.** -/
theorem the_three_corner_numbers_of_a_round_multiply_to_a_number_read_off_the_three_signs
    (a b c : ℤ) :
    qmul ⟨1, 0, c, 0⟩ (qmul ⟨1, b, 0, 0⟩ ⟨1, 0, 0, a⟩) =
      ⟨1 + a * b * c, b + a * c, c - a * b, a - b * c⟩ := by
  ext <;> simp only [qmul] <;> ring

/-- **2. For signs.** Where the three signs multiply to one the way keeps its heading and carries an eighth
turn on or back, doubled; where they multiply to minus one it comes out on the other heading and carries a
number on the second heading. -/
theorem a_way_that_keeps_its_heading_through_a_round_carries_an_eighth_turn_on_or_back_and_one_that_comes_out_on_the_other_heading_a_number_on_the_second_heading
    (a b c : ℤ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    (a * b * c = 1 →
        qmul ⟨1, 0, c, 0⟩ (qmul ⟨1, b, 0, 0⟩ ⟨1, 0, 0, a⟩) = ⟨2, 2 * b, 0, 0⟩) ∧
      (a * b * c = -1 →
        qmul ⟨1, 0, c, 0⟩ (qmul ⟨1, b, 0, 0⟩ ⟨1, 0, 0, a⟩) = ⟨0, 0, 2 * c, 2 * a⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [the_three_corner_numbers_of_a_round_multiply_to_a_number_read_off_the_three_signs]
    refine Num4.ext ?_ ?_ ?_ ?_
    · linear_combination h
    · linear_combination b * h - a * c * hb
    · linear_combination (-c) * h + a * b * hc
    · linear_combination (-a) * h + b * c * ha
  · rw [the_three_corner_numbers_of_a_round_multiply_to_a_number_read_off_the_three_signs]
    refine Num4.ext ?_ ?_ ?_ ?_
    · linear_combination h
    · linear_combination b * h - a * c * hb
    · linear_combination (-c) * h + a * b * hc
    · linear_combination (-a) * h + b * c * ha

/-- **3. Three records of any field onto the forward first heading, source by source.** -/
theorem three_records_of_any_field_onto_the_forward_first_heading_source_by_source
    (ψ : V3 → Headings6) (p : V3) :
    (fieldStep3N (fieldStep3N (fieldStep3N ψ)) p).px =
      nadd
        (nadd
          (nadd (qmul ⟨2, 2, 0, 0⟩ (ψ ⟨p.x - 1, p.y - 1, p.z - 1⟩).px)
            (qmul ⟨2, -2, 0, 0⟩ (ψ ⟨p.x - 1, p.y - 1, p.z + 1⟩).px))
          (nadd (qmul ⟨2, -2, 0, 0⟩ (ψ ⟨p.x - 1, p.y + 1, p.z - 1⟩).px)
            (qmul ⟨2, 2, 0, 0⟩ (ψ ⟨p.x - 1, p.y + 1, p.z + 1⟩).px)))
        (nadd
          (nadd (qmul ⟨0, 0, 2, -2⟩ (ψ ⟨p.x - 1, p.y - 1, p.z - 1⟩).mx)
            (qmul ⟨0, 0, -2, -2⟩ (ψ ⟨p.x - 1, p.y - 1, p.z + 1⟩).mx))
          (nadd (qmul ⟨0, 0, 2, 2⟩ (ψ ⟨p.x - 1, p.y + 1, p.z - 1⟩).mx)
            (qmul ⟨0, 0, -2, 2⟩ (ψ ⟨p.x - 1, p.y + 1, p.z + 1⟩).mx))) := by
  simp only [fieldStep3N, tableStep3N]
  ext <;> simp only [nadd, qmul] <;> ring

/-- **4. The same onto the backward first heading.** -/
theorem three_records_of_any_field_onto_the_backward_first_heading_source_by_source
    (ψ : V3 → Headings6) (p : V3) :
    (fieldStep3N (fieldStep3N (fieldStep3N ψ)) p).mx =
      nadd
        (nadd
          (nadd (qmul ⟨2, 2, 0, 0⟩ (ψ ⟨p.x + 1, p.y - 1, p.z - 1⟩).mx)
            (qmul ⟨2, -2, 0, 0⟩ (ψ ⟨p.x + 1, p.y - 1, p.z + 1⟩).mx))
          (nadd (qmul ⟨2, -2, 0, 0⟩ (ψ ⟨p.x + 1, p.y + 1, p.z - 1⟩).mx)
            (qmul ⟨2, 2, 0, 0⟩ (ψ ⟨p.x + 1, p.y + 1, p.z + 1⟩).mx)))
        (nadd
          (nadd (qmul ⟨0, 0, -2, 2⟩ (ψ ⟨p.x + 1, p.y - 1, p.z - 1⟩).px)
            (qmul ⟨0, 0, 2, 2⟩ (ψ ⟨p.x + 1, p.y - 1, p.z + 1⟩).px))
          (nadd (qmul ⟨0, 0, -2, -2⟩ (ψ ⟨p.x + 1, p.y + 1, p.z - 1⟩).px)
            (qmul ⟨0, 0, 2, -2⟩ (ψ ⟨p.x + 1, p.y + 1, p.z + 1⟩).px))) := by
  simp only [fieldStep3N, tableStep3N]
  ext <;> simp only [nadd, qmul] <;> ring

/-- **5. Two rounds along one way.** Two eighth turns multiply as stated; both on are the knock eightfold,
one on and one back are eight plain, both back are the knock back eightfold; and a way that comes out on
the other heading and goes back the way it came carries the reverse, eightfold. -/
theorem two_rounds_straight_on_are_the_knock_eightfold_one_on_and_one_back_are_plain_and_there_and_back_is_the_reverse_eightfold
    (a b c : ℤ) (ha : a * a = 1) (hc : c * c = 1) :
    qmul ⟨2, 2 * c, 0, 0⟩ ⟨2, 2 * b, 0, 0⟩ = ⟨4 - 4 * b * c, 4 * b + 4 * c, 0, 0⟩ ∧
      qmul ⟨2, 2, 0, 0⟩ ⟨2, 2, 0, 0⟩ = ⟨0, 8, 0, 0⟩ ∧
      qmul ⟨2, -2, 0, 0⟩ ⟨2, 2, 0, 0⟩ = ⟨8, 0, 0, 0⟩ ∧
      qmul ⟨2, -2, 0, 0⟩ ⟨2, -2, 0, 0⟩ = ⟨0, -8, 0, 0⟩ ∧
      qmul ⟨0, 0, 2 * c, 2 * a⟩ ⟨0, 0, 2 * c, 2 * a⟩ = ⟨-8, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp only [qmul] <;> ring
  · ext <;> simp only [qmul] <;> ring
  · ext <;> simp only [qmul] <;> ring
  · ext <;> simp only [qmul] <;> ring
  · refine Num4.ext ?_ ?_ ?_ ?_ <;> simp only [qmul]
    · linear_combination (-4 : ℤ) * hc - 4 * ha
    · ring
    · ring
    · ring

/-- **6. A field that is the same everywhere.** One record of it is the table of one record at every place,
and six records are sixty-four times it. -/
theorem one_record_of_a_field_that_is_the_same_everywhere_is_the_table_at_every_place_and_six_records_are_sixty_four_times_it
    (X : Headings6) :
    fieldStep3N (fun _ => X) = (fun _ => tableStep3N X) ∧
      fieldStep3N (fieldStep3N (fieldStep3N (fieldStep3N (fieldStep3N (fieldStep3N
        (fun _ => X)))))) = fun _ => h6scale 64 X := by
  have h1 : ∀ Y : Headings6, fieldStep3N (fun _ => Y) = (fun _ => tableStep3N Y) := fun Y => by
    funext p
    ext <;> simp only [fieldStep3N]
  have r3 : ∀ Y : Headings6, tableStep3N (tableStep3N (tableStep3N Y)) = h6scale 8 Y := fun Y => by
    ext <;> simp only [tableStep3N, h6scale, nscale, nadd, qmul] <;> ring
  refine ⟨h1 X, ?_⟩
  rw [h1, h1, h1, h1, h1, h1, r3 X, r3 (h6scale 8 X)]
  funext p
  ext <;> simp only [h6scale, nscale] <;> ring

end APFSib.AWayOfTheRule
