/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_with_three_directions_the_rule_on_file_stays_on_one_line_for_a_round_and_the_six_heading_rule_does_not
title: With three directions: through one round of the rule now on file every way's number is four times a number with one part only, and two ways from one start that end at one place with one heading count together a plain number; under the rule with six headings two ways from one start that meet count together a number with a second part, and at four records a total from one way has parts of two sizes
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 14:37 HST, to this seat's question "Shall I check next whether the same
 holds with three directions?": "Yes". A direction; no ruling.
 Def_APFPaper6_TotalsOverWaysByEndHeading3 (this pass). His ruling of 2026-11-19 13:31 HST that at a
 place with three directions a way holds one two-part number, read along each of the three axes, and
 nothing more; by its record, six numbers at a place, one for each heading, is withdrawn. His ruling
 of 2026-11-19 09:56 HST that two ways meet only at the same place with the same heading.
 Thm_APFPaper6_ways_from_one_start_lie_on_one_line_and_a_finer_direction_needs_two_starting_headings
 (pass 118), which this follows for three directions.
consumes_inputs: none.
statement: on the grid world's own corner numbers with three directions.
 THE RULE NOW ON FILE, one round of six records.
 (one_round_of_the_rule_on_file_multiplies_by_four_times_a_number_with_one_part) for every choice of
 signs, the number of the way through one round weighs sixteen and has three of its four parts nothing.
 (after_one_round_two_ways_that_meet_count_together_a_plain_number) two ways through one round from one
 heading that end at one place with one heading: the mirror of the one times the other has its last
 three parts nothing.
 (five_records_of_the_rule_on_file_two_ways_meet_and_add) the total over the ways of five records from
 the origin with the heading plus x that end at (-1, 0, -2) with the heading minus x is (0, 0, 8, 0).
 THE RULE WITH SIX HEADINGS AND REVERSED CORNERS (pass 67), which is NOT the rule now on file.
 (under_the_six_heading_rule_two_ways_that_meet_count_together_more_than_a_sign) from the origin with
 the heading plus x, the way by minus y, minus z, minus y has the number (-2, 0, 0, 2); the way by
 minus z, minus y, minus y has the number (1, -1, 1, -1); they end at one place with one heading; and
 the mirror of the first times the second is (-4, 4, 0, 0).
 (under_the_six_heading_rule_a_total_from_one_way_has_parts_of_two_sizes_at_four_records) the total
 over the ways of four records from the origin with the heading plus x that end at (0, -3, -1) with
 the heading minus y is (-3, -1, 1, 3).
reading: with three directions the answer turns on the rule. Under the rule his ruling of 13:31 HST
 left on file, ways from one start that meet still differ only by a sign, for one round. Under the
 rule that ruling set aside, one way does give directions between.
not_claimed: that the rule on file stays on one line for every number of rounds: BY HAND, and by
 machine to eighteen records; typed here for one round only. That a single way's number under the
 six-heading rule always has its parts of one size: by machine only. That either rule is the ledger's
 rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_TotalsOverWaysByEndHeading3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- Through one round of the rule now on file, a way's number weighs sixteen and has three of its
four parts nothing: it is four times a number with one part only. -/
theorem one_round_of_the_rule_on_file_multiplies_by_four_times_a_number_with_one_part :
    ∀ s0 s1 s2 s4 s5 : Bool,
      weight (roundNum s0 s1 s2 s4 s5) = 16 ∧
        (((roundNum s0 s1 s2 s4 s5).x = 0 ∧ (roundNum s0 s1 s2 s4 s5).y = 0 ∧
              (roundNum s0 s1 s2 s4 s5).z = 0) ∨
          ((roundNum s0 s1 s2 s4 s5).r = 0 ∧ (roundNum s0 s1 s2 s4 s5).y = 0 ∧
              (roundNum s0 s1 s2 s4 s5).z = 0) ∨
          ((roundNum s0 s1 s2 s4 s5).r = 0 ∧ (roundNum s0 s1 s2 s4 s5).x = 0 ∧
              (roundNum s0 s1 s2 s4 s5).z = 0) ∨
          ((roundNum s0 s1 s2 s4 s5).r = 0 ∧ (roundNum s0 s1 s2 s4 s5).x = 0 ∧
              (roundNum s0 s1 s2 s4 s5).y = 0)) := by
  decide

/-- After one round, two ways from one heading that end at one place with one heading count
together a plain number. -/
theorem after_one_round_two_ways_that_meet_count_together_a_plain_number :
    ∀ s0 s1 s2 s4 s5 t1 t2 t4 t5 : Bool,
      roundEnd ⟨0, 0, 0⟩ s1 s2 s4 s5 = roundEnd ⟨0, 0, 0⟩ t1 t2 t4 t5 → s5 = t5 →
        (qmul (qconj (roundNum s0 s1 s2 s4 s5)) (roundNum s0 t1 t2 t4 t5)).x = 0 ∧
          (qmul (qconj (roundNum s0 s1 s2 s4 s5)) (roundNum s0 t1 t2 t4 t5)).y = 0 ∧
          (qmul (qconj (roundNum s0 s1 s2 s4 s5)) (roundNum s0 t1 t2 t4 t5)).z = 0 := by
  decide

/-- Five records of the rule now on file: the ways from the origin with the heading plus x that
end at one place with the heading minus x total a number with one part. -/
theorem five_records_of_the_rule_on_file_two_ways_meet_and_add :
    wayTotal3L [(0, 1, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1), (0, 0, 1)]
        (fun q g => if q = ⟨-1, 0, -2⟩ ∧ g = Heading.mx then 1 else 0) ⟨0, 0, 0⟩ .px =
      ⟨0, 0, 8, 0⟩ := by
  decide +kernel

/-- Under the rule with six headings, two ways from one start that end at one place with one
heading count together a number with a second part. -/
theorem under_the_six_heading_rule_two_ways_that_meet_count_together_more_than_a_sign :
    qmul (qmul (cornerNumK .mz .my) (cornerNumK .my .mz)) (cornerNumK .px .my) = ⟨-2, 0, 0, 2⟩ ∧
      qmul (qmul (cornerNumK .my .my) (cornerNumK .mz .my)) (cornerNumK .px .mz) =
        ⟨1, -1, 1, -1⟩ ∧
      stepTo3 (stepTo3 (stepTo3 ⟨0, 0, 0⟩ .my) .mz) .my =
        stepTo3 (stepTo3 (stepTo3 ⟨0, 0, 0⟩ .mz) .my) .my ∧
      qmul (qconj ⟨-2, 0, 0, 2⟩) ⟨1, -1, 1, -1⟩ = ⟨-4, 4, 0, 0⟩ := by
  decide

/-- Under the rule with six headings, at four records a total from one way has parts of two
sizes. -/
theorem under_the_six_heading_rule_a_total_from_one_way_has_parts_of_two_sizes_at_four_records :
    wayTotal3K 4 (fun q g => if q = ⟨0, -3, -1⟩ ∧ g = Heading.my then 1 else 0) ⟨0, 0, 0⟩ .px =
      ⟨-3, -1, 1, 3⟩ := by
  decide

end APFPaper6.TurnRule3
