/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_the_typed_rule_meets_the_ruling_on_corners_and_three_of_its_records_on_a_wave_have_the_published_coefficients
title: The typed rule of pass 139 meets the ruling on corners, under that ruling its axis units are forced square, and three of its records on a wave are three one-axis turns in a row with the published coefficients
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 08:43 HST: "Yes", to this seat's question "Shall I tie the typed rule of pass
 139 to these theorems next, so the chain from your ruling to the published automaton is typed end to
 end?". His ruling of 2026-11-21 08:14 HST (at a corner the quarter turn of what a way holds is about the
 third axis; this seat's record). Def_APFPaper6_AWaysNumberAsAMemberOfARing (this pass);
 Def_APFPaper6_TheModelLaidOnTheHeadings (pass 139: recordF, runF, hopBack, hopOn);
 Def_APFPaper6_TheRuleInWholeNumbersOnAList (sideOf, axisUnit, numPlus, numMinus); the theorem files of
 passes 156 and 157. The published coefficients: G. M. D'Ariano and P. Perinotti, arXiv 1306.1934v2,
 eqs. 26 to 28 and 33, read on the page by this seat (notes of passes 154 and 155).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED, for the numbers and the rule of this seat's definition files.
 Nothing here is derived from the declared inputs. That a way's number has four whole parts, and that
 the typed rule is the rule of the grid world, are SUPPLIED.
statement:
 (the first five) the ring's product, sum, one, nothing and reverse are qmul, numPlus and the plain ones.
 (the_three_axis_units) the units of the three axes.
 (for_a_ways_number_what_gives_nothing_when_doubled_is_nothing) the hypothesis of passes 156 and 157 holds.
 (the_axis_units_of_the_typed_rule_have_square_minus_one_and_the_third_is_the_product).
 (the_axis_units_of_the_typed_rule_meet_the_ruling_on_corners) one plus the third unit carries the first
 to the second and the second to minus the first.
 (under_the_ruling_on_corners_the_axis_units_of_a_ways_number_are_square) pass 156's theorem for a way's
 number: any three units that meet the ruling are square, with the third the product of the first two.
 (a_ways_number_has_no_fourth_unit_square_to_the_three_on_file) pass 157's theorem for a way's number.
 (in_the_typed_rule_each_corner_of_the_cycle_is_a_quarter_turn_about_the_third_axis) for the four corners
 of the cycle x y z z y x: the piece that goes forward along one axis and then forward along the next is
 one plus or minus the third unit, times the piece that went forward along the first.
 (a_record_of_the_typed_rule_along_the_first_axis_on_a_wave, and the second, and the third) where the
 number one hop back is the number here times p less q i on the far side, and one hop on is the number
 here times p plus q i, one record is twice (p less q times the axis's unit) on the near side.
 (the_product_of_numbers_of_ways_goes_in_any_grouping).
 (three_records_of_the_typed_rule_on_a_wave) on a wave along all three axes, the records x, y, z in a row
 are three such turns in a row, each doubled.
 (three_one_axis_turns_in_a_row_have_the_published_coefficients) three one-axis turns in the order x, y, z
 have first part ccc less sss and the other parts minus (scc plus css), minus (csc less scs), minus
 (ccs plus ssc); in the order z, y, x they have ccc plus sss and minus (scc less css), minus (csc plus
 scs), minus (ccs less ssc). Here c and s are whole numbers standing for the cosines and sines.
reading: by hand, this seat's. p and q stand for the cosine and sine of the wave number a hop; the typed
 statements hold for any whole numbers. That the listed coefficients are those of the published automata
 is by reading the page; the page is not typed.
not_claimed: that the published theorem is proved; that the rule on file is forced; waves with cosines
 and sines that are not whole numbers; the six-record cycle; the joining turn; anything about rates.
-/
import Definitions.Def_APFPaper6_AWaysNumberAsAMemberOfARing
import Definitions.Def_APFPaper6_TheModelLaidOnTheHeadings
import Theorems.Thm_APFPaper6_a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
import Theorems.Thm_APFPaper6_with_the_third_side_the_product_of_the_first_two_nothing_is_square_to_all_three
import Mathlib.Tactic.Ring

namespace APFPaper6.TurnRule3

theorem the_product_of_two_numbers_of_ways_is_the_ring_product (a b : Num4) : a * b = qmul a b := rfl

theorem the_sum_of_two_numbers_of_ways_is_the_ring_sum (a b : Num4) : a + b = numPlus a b := rfl

theorem the_one_of_the_ring_of_numbers_of_ways : (1 : Num4) = ⟨1, 0, 0, 0⟩ := rfl

theorem the_nothing_of_the_ring_of_numbers_of_ways : (0 : Num4) = ⟨0, 0, 0, 0⟩ := rfl

theorem the_reverse_in_the_ring_of_numbers_of_ways (a : Num4) :
    -a = ⟨-a.r, -a.x, -a.y, -a.z⟩ := rfl

theorem the_three_axis_units :
    axisUnit 0 = ⟨0, 1, 0, 0⟩ ∧ axisUnit 1 = ⟨0, 0, 1, 0⟩ ∧ axisUnit 2 = ⟨0, 0, 0, 1⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem for_a_ways_number_what_gives_nothing_when_doubled_is_nothing (x : Num4) (h : x + x = 0) :
    x = 0 := by
  change numPlus x x = (⟨0, 0, 0, 0⟩ : Num4) at h
  have hr := congrArg Num4.r h
  have hx := congrArg Num4.x h
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  simp only [numPlus] at hr hx hy hz
  change x = (⟨0, 0, 0, 0⟩ : Num4)
  ext
  · show x.r = 0; omega
  · show x.x = 0; omega
  · show x.y = 0; omega
  · show x.z = 0; omega

theorem the_axis_units_of_the_typed_rule_have_square_minus_one_and_the_third_is_the_product :
    axisUnit 0 * axisUnit 0 = -1 ∧ axisUnit 1 * axisUnit 1 = -1 ∧ axisUnit 2 * axisUnit 2 = -1
      ∧ axisUnit 2 = axisUnit 0 * axisUnit 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem the_axis_units_of_the_typed_rule_meet_the_ruling_on_corners :
    (1 + axisUnit 2) * axisUnit 0 = axisUnit 1 * (1 + axisUnit 2)
      ∧ (1 + axisUnit 2) * axisUnit 1 = -(axisUnit 0 * (1 + axisUnit 2)) := by
  constructor <;> rfl

theorem under_the_ruling_on_corners_the_axis_units_of_a_ways_number_are_square
    (a b c : Num4) (ha : a * a = -1) (hc : c * c = -1)
    (h1 : (1 + c) * a = b * (1 + c)) (h2 : (1 + c) * b = -(a * (1 + c))) :
    c * a = -(a * c) ∧ b = c * a ∧ c = a * b ∧ a * b = -(b * a) ∧ b * c = -(c * b) :=
  APFPaper6.CornerSquare.a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
    a b c ha hc for_a_ways_number_what_gives_nothing_when_doubled_is_nothing h1 h2

theorem a_ways_number_has_no_fourth_unit_square_to_the_three_on_file (d : Num4)
    (h0 : d * axisUnit 0 = -(axisUnit 0 * d)) (h1 : d * axisUnit 1 = -(axisUnit 1 * d))
    (h2 : d * axisUnit 2 = -(axisUnit 2 * d)) : d = 0 := by
  have hu := the_axis_units_of_the_typed_rule_have_square_minus_one_and_the_third_is_the_product
  have hab : axisUnit 0 * axisUnit 1 = -(axisUnit 1 * axisUnit 0) := by rfl
  refine APFPaper6.CornerSquare.with_the_third_side_the_product_of_the_first_two_nothing_is_square_to_all_three
    (axisUnit 0) (axisUnit 1) d hu.1 hu.2.1 hab
    for_a_ways_number_what_gives_nothing_when_doubled_is_nothing h0 h1 ?_
  rw [← hu.2.2.2]; exact h2

theorem in_the_typed_rule_each_corner_of_the_cycle_is_a_quarter_turn_about_the_third_axis (q : Num4) :
    numPlus (numPlus q (sideOf 0 q)) (sideOf 1 (numPlus q (sideOf 0 q)))
        = qmul ⟨1, 0, 0, 1⟩ (numPlus q (sideOf 0 q))
      ∧ numPlus (numPlus q (sideOf 1 q)) (sideOf 2 (numPlus q (sideOf 1 q)))
        = qmul ⟨1, 1, 0, 0⟩ (numPlus q (sideOf 1 q))
      ∧ numPlus (numPlus q (sideOf 2 q)) (sideOf 1 (numPlus q (sideOf 2 q)))
        = qmul ⟨1, -1, 0, 0⟩ (numPlus q (sideOf 2 q))
      ∧ numPlus (numPlus q (sideOf 1 q)) (sideOf 0 (numPlus q (sideOf 1 q)))
        = qmul ⟨1, 0, 0, -1⟩ (numPlus q (sideOf 1 q)) := by
  obtain ⟨u0, u1, u2⟩ := the_three_axis_units
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp only [numPlus, sideOf, qmul, u0, u1, u2] <;> ring

theorem a_record_of_the_typed_rule_along_the_first_axis_on_a_wave (Q : V3 → Num4) (x : V3) (p q : ℤ)
    (hb : Q (hopBack 0 x) = qmul (Q x) ⟨p, -q, 0, 0⟩) (ho : Q (hopOn 0 x) = qmul (Q x) ⟨p, q, 0, 0⟩) :
    recordF 0 Q x = qmul ⟨2 * p, -(2 * q), 0, 0⟩ (Q x) := by
  obtain ⟨u0, _, _⟩ := the_three_axis_units
  simp only [recordF]
  rw [hb, ho]
  ext <;> simp only [numPlus, numMinus, sideOf, qmul, u0] <;> ring

theorem a_record_of_the_typed_rule_along_the_second_axis_on_a_wave (Q : V3 → Num4) (x : V3) (p q : ℤ)
    (hb : Q (hopBack 1 x) = qmul (Q x) ⟨p, -q, 0, 0⟩) (ho : Q (hopOn 1 x) = qmul (Q x) ⟨p, q, 0, 0⟩) :
    recordF 1 Q x = qmul ⟨2 * p, 0, -(2 * q), 0⟩ (Q x) := by
  obtain ⟨_, u1, _⟩ := the_three_axis_units
  simp only [recordF]
  rw [hb, ho]
  ext <;> simp only [numPlus, numMinus, sideOf, qmul, u1] <;> ring

theorem a_record_of_the_typed_rule_along_the_third_axis_on_a_wave (Q : V3 → Num4) (x : V3) (p q : ℤ)
    (hb : Q (hopBack 2 x) = qmul (Q x) ⟨p, -q, 0, 0⟩) (ho : Q (hopOn 2 x) = qmul (Q x) ⟨p, q, 0, 0⟩) :
    recordF 2 Q x = qmul ⟨2 * p, 0, 0, -(2 * q)⟩ (Q x) := by
  obtain ⟨_, _, u2⟩ := the_three_axis_units
  simp only [recordF]
  rw [hb, ho]
  ext <;> simp only [numPlus, numMinus, sideOf, qmul, u2] <;> ring

theorem the_product_of_numbers_of_ways_goes_in_any_grouping (a b c : Num4) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  ext <;> simp only [qmul] <;> ring

theorem three_records_of_the_typed_rule_on_a_wave (Q : V3 → Num4) (p1 q1 p2 q2 p3 q3 : ℤ)
    (h0b : ∀ y, Q (hopBack 0 y) = qmul (Q y) ⟨p1, -q1, 0, 0⟩)
    (h0o : ∀ y, Q (hopOn 0 y) = qmul (Q y) ⟨p1, q1, 0, 0⟩)
    (h1b : ∀ y, Q (hopBack 1 y) = qmul (Q y) ⟨p2, -q2, 0, 0⟩)
    (h1o : ∀ y, Q (hopOn 1 y) = qmul (Q y) ⟨p2, q2, 0, 0⟩)
    (h2b : ∀ y, Q (hopBack 2 y) = qmul (Q y) ⟨p3, -q3, 0, 0⟩)
    (h2o : ∀ y, Q (hopOn 2 y) = qmul (Q y) ⟨p3, q3, 0, 0⟩) (x : V3) :
    runF [0, 1, 2] Q x
      = qmul ⟨2 * p3, 0, 0, -(2 * q3)⟩
          (qmul ⟨2 * p2, 0, -(2 * q2), 0⟩ (qmul ⟨2 * p1, -(2 * q1), 0, 0⟩ (Q x))) := by
  have r0 : ∀ y, recordF 0 Q y = qmul ⟨2 * p1, -(2 * q1), 0, 0⟩ (Q y) := fun y =>
    a_record_of_the_typed_rule_along_the_first_axis_on_a_wave Q y p1 q1 (h0b y) (h0o y)
  have r1 : ∀ y, recordF 1 (recordF 0 Q) y
      = qmul ⟨2 * p2, 0, -(2 * q2), 0⟩ (qmul ⟨2 * p1, -(2 * q1), 0, 0⟩ (Q y)) := by
    intro y
    have hb : recordF 0 Q (hopBack 1 y) = qmul (recordF 0 Q y) ⟨p2, -q2, 0, 0⟩ := by
      rw [r0 (hopBack 1 y), r0 y, h1b y, the_product_of_numbers_of_ways_goes_in_any_grouping]
    have ho : recordF 0 Q (hopOn 1 y) = qmul (recordF 0 Q y) ⟨p2, q2, 0, 0⟩ := by
      rw [r0 (hopOn 1 y), r0 y, h1o y, the_product_of_numbers_of_ways_goes_in_any_grouping]
    rw [a_record_of_the_typed_rule_along_the_second_axis_on_a_wave (recordF 0 Q) y p2 q2 hb ho, r0 y]
  have hb : recordF 1 (recordF 0 Q) (hopBack 2 x)
      = qmul (recordF 1 (recordF 0 Q) x) ⟨p3, -q3, 0, 0⟩ := by
    rw [r1 (hopBack 2 x), r1 x, h2b x, the_product_of_numbers_of_ways_goes_in_any_grouping,
      the_product_of_numbers_of_ways_goes_in_any_grouping]
  have ho : recordF 1 (recordF 0 Q) (hopOn 2 x)
      = qmul (recordF 1 (recordF 0 Q) x) ⟨p3, q3, 0, 0⟩ := by
    rw [r1 (hopOn 2 x), r1 x, h2o x, the_product_of_numbers_of_ways_goes_in_any_grouping,
      the_product_of_numbers_of_ways_goes_in_any_grouping]
  show recordF 2 (recordF 1 (recordF 0 Q)) x = _
  rw [a_record_of_the_typed_rule_along_the_third_axis_on_a_wave (recordF 1 (recordF 0 Q)) x p3 q3 hb ho,
    r1 x]

theorem three_one_axis_turns_in_a_row_have_the_published_coefficients (p1 q1 p2 q2 p3 q3 : ℤ) :
    qmul ⟨p3, 0, 0, -q3⟩ (qmul ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩)
        = ⟨p1 * p2 * p3 - q1 * q2 * q3, -(q1 * p2 * p3 + p1 * q2 * q3),
            -(p1 * q2 * p3 - q1 * p2 * q3), -(p1 * p2 * q3 + q1 * q2 * p3)⟩
      ∧ qmul ⟨p1, -q1, 0, 0⟩ (qmul ⟨p2, 0, -q2, 0⟩ ⟨p3, 0, 0, -q3⟩)
        = ⟨p1 * p2 * p3 + q1 * q2 * q3, -(q1 * p2 * p3 - p1 * q2 * q3),
            -(p1 * q2 * p3 + q1 * p2 * q3), -(p1 * p2 * q3 - q1 * q2 * p3)⟩ := by
  constructor <;> ext <;> simp only [qmul] <;> ring

end APFPaper6.TurnRule3
