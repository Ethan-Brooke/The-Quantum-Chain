/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_with_parts_in_any_ring_the_ruling_forces_square_sides_and_three_records_on_any_wave_have_the_published_coefficients
title: For a way's number with parts in any commutative ring, the real numbers among them: without the ruling on corners two sides stand at any angle, under it they are square, and three records on any wave are three one-axis turns in a row with the published coefficients
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:04 HST: "box up - yes, proceed", to this seat's question "Shall I close the
 first gap next, by typing a way's number with real parts and proving the wave theorems over it?". His
 ruling of 2026-11-21 08:14 HST (this seat's record). Def_APFPaper6_AWaysNumberWithPartsInAnyRing (this
 pass); the theorem files of passes 156 and 158. The published coefficients: G. M. D'Ariano and
 P. Perinotti, arXiv 1306.1934v2, eqs. 26 to 28 and 33, read on the page (notes of passes 154, 155).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED, for the numbers and the rule of this seat's definition files.
 Nothing here is derived from the declared inputs. K is any commutative ring; the real numbers are one,
 and are not brought in. The hypothesis `hK`, where used, says that in K what gives nothing when doubled
 is nothing.
statement:
 (the first four, and the_three_units) the ring's operations and the three units, written out.
 (halving_for_a_number_with_parts_in_a_ring) from hK, the same for numbers.
 (under_the_ruling_on_corners_the_units_of_a_number_with_parts_in_a_ring_are_square) pass 156's theorem
 for these numbers.
 (without_the_ruling_two_sides_with_parts_in_a_ring_stand_at_any_angle) for p and q with p squared plus q
 squared one: p times the first unit plus q times the third has square minus one; it and the second
 unit are square; its two products with the first unit both have first part minus p, and their other
 parts are opposite. So they are square only when p doubled is nothing.
 (the_units_with_parts_in_a_ring_meet_the_ruling_on_corners).
 (with_parts_in_a_ring_each_corner_of_the_cycle_is_a_quarter_turn_about_the_third_axis).
 (a_record_along_the_first_axis_on_a_wave_with_parts_in_a_ring, and the second, and the third) where one
 hop back is the number here times p less q i on the far side, and one hop on is it times p plus q i:
 one record is twice (p less q times the axis's unit) on the near side. Any p and q in K.
 (the_product_with_parts_in_a_ring_goes_in_any_grouping).
 (three_records_on_a_wave_with_parts_in_a_ring) the records x, y, z on a wave are three such turns in a
 row, each doubled.
 (three_one_axis_turns_in_a_row_with_parts_in_a_ring_have_the_published_coefficients) as pass 158's, for
 any members of K.
 (reading_whole_parts_keeps_the_product, the sum, the difference, the three side maps) and
 (on_whole_numbers_the_rule_with_parts_in_a_ring_is_the_typed_rule): a record of this rule on numbers
 with whole parts read into K is the record of the typed rule of pass 139, read into K.
reading: by hand, this seat's. With K the real numbers, p and q the cosine and sine of the wave number a
 hop, the wave theorems are about every wave. That the listed coefficients are the published ones is by
 reading the page.
not_claimed: that the published theorem is proved; that the rule is forced; the six-record cycle; the
 joining turn; anything about rates; that a way's number has parts that are not whole.
-/
import Definitions.Def_APFPaper6_AWaysNumberWithPartsInAnyRing
import Theorems.Thm_APFPaper6_a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
import Theorems.Thm_APFPaper6_the_typed_rule_meets_the_ruling_on_corners_and_three_of_its_records_on_a_wave_have_the_published_coefficients
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem the_ring_product_is_qmulK (a b : NumK K) : a * b = qmulK a b := rfl

theorem the_ring_sum_is_plusK (a b : NumK K) : a + b = plusK a b := rfl

theorem the_one_of_the_ring_with_parts : (1 : NumK K) = ⟨1, 0, 0, 0⟩ := rfl

theorem the_ring_reverse_is (a : NumK K) : -a = ⟨-a.r, -a.x, -a.y, -a.z⟩ := rfl

theorem the_three_units :
    (unitK 0 : NumK K) = ⟨0, 1, 0, 0⟩ ∧ (unitK 1 : NumK K) = ⟨0, 0, 1, 0⟩
      ∧ (unitK 2 : NumK K) = ⟨0, 0, 0, 1⟩ := ⟨rfl, rfl, rfl⟩

theorem halving_for_a_number_with_parts_in_a_ring (hK : ∀ t : K, t + t = 0 → t = 0)
    (x : NumK K) (h : x + x = 0) : x = 0 := by
  change plusK x x = (⟨0, 0, 0, 0⟩ : NumK K) at h
  have hr := congrArg NumK.r h
  have hx := congrArg NumK.x h
  have hy := congrArg NumK.y h
  have hz := congrArg NumK.z h
  simp only [plusK] at hr hx hy hz
  change x = (⟨0, 0, 0, 0⟩ : NumK K)
  ext
  · exact hK _ hr
  · exact hK _ hx
  · exact hK _ hy
  · exact hK _ hz

theorem under_the_ruling_on_corners_the_units_of_a_number_with_parts_in_a_ring_are_square
    (hK : ∀ t : K, t + t = 0 → t = 0) (a b c : NumK K) (ha : a * a = -1) (hc : c * c = -1)
    (h1 : (1 + c) * a = b * (1 + c)) (h2 : (1 + c) * b = -(a * (1 + c))) :
    c * a = -(a * c) ∧ b = c * a ∧ c = a * b ∧ a * b = -(b * a) ∧ b * c = -(c * b) :=
  APFPaper6.CornerSquare.a_corner_that_is_a_quarter_turn_about_the_third_axis_makes_the_three_sides_square
    a b c ha hc (halving_for_a_number_with_parts_in_a_ring hK) h1 h2

theorem without_the_ruling_two_sides_with_parts_in_a_ring_stand_at_any_angle (p q : K)
    (hpq : p * p + q * q = 1) :
    qmulK (⟨0, p, 0, q⟩ : NumK K) ⟨0, p, 0, q⟩ = ⟨-1, 0, 0, 0⟩
      ∧ qmulK (unitK 1) (⟨0, p, 0, q⟩ : NumK K) = ⟨0, q, 0, -p⟩
      ∧ qmulK (⟨0, p, 0, q⟩ : NumK K) (unitK 1) = ⟨0, -q, 0, p⟩
      ∧ qmulK (unitK 0) (⟨0, p, 0, q⟩ : NumK K) = ⟨-p, 0, -q, 0⟩
      ∧ qmulK (⟨0, p, 0, q⟩ : NumK K) (unitK 0) = ⟨-p, 0, q, 0⟩ := by
  obtain ⟨u0, u1, _⟩ := the_three_units (K := K)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext
    · simp only [qmulK]; linear_combination -hpq
    · simp only [qmulK]; ring
    · simp only [qmulK]; ring
    · simp only [qmulK]; ring
  · ext <;> simp only [qmulK, u1] <;> ring
  · ext <;> simp only [qmulK, u1] <;> ring
  · ext <;> simp only [qmulK, u0] <;> ring
  · ext <;> simp only [qmulK, u0] <;> ring

theorem the_units_with_parts_in_a_ring_meet_the_ruling_on_corners :
    (1 + unitK 2) * (unitK 0 : NumK K) = unitK 1 * (1 + unitK 2)
      ∧ (1 + unitK 2) * (unitK 1 : NumK K) = -(unitK 0 * (1 + unitK 2)) := by
  obtain ⟨u0, u1, u2⟩ := the_three_units (K := K)
  constructor <;> ext <;>
    simp only [the_ring_product_is_qmulK, the_ring_sum_is_plusK, the_one_of_the_ring_with_parts,
      the_ring_reverse_is, qmulK, plusK, u0, u1, u2] <;> ring

theorem with_parts_in_a_ring_each_corner_of_the_cycle_is_a_quarter_turn_about_the_third_axis
    (q : NumK K) :
    plusK (plusK q (sideK 0 q)) (sideK 1 (plusK q (sideK 0 q)))
        = qmulK ⟨1, 0, 0, 1⟩ (plusK q (sideK 0 q))
      ∧ plusK (plusK q (sideK 1 q)) (sideK 2 (plusK q (sideK 1 q)))
        = qmulK ⟨1, 1, 0, 0⟩ (plusK q (sideK 1 q))
      ∧ plusK (plusK q (sideK 2 q)) (sideK 1 (plusK q (sideK 2 q)))
        = qmulK ⟨1, -1, 0, 0⟩ (plusK q (sideK 2 q))
      ∧ plusK (plusK q (sideK 1 q)) (sideK 0 (plusK q (sideK 1 q)))
        = qmulK ⟨1, 0, 0, -1⟩ (plusK q (sideK 1 q)) := by
  obtain ⟨u0, u1, u2⟩ := the_three_units (K := K)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp only [plusK, sideK, qmulK, u0, u1, u2] <;> ring

theorem a_record_along_the_first_axis_on_a_wave_with_parts_in_a_ring (Q : V3 → NumK K) (x : V3)
    (p q : K) (hb : Q (hopBack 0 x) = qmulK (Q x) ⟨p, -q, 0, 0⟩)
    (ho : Q (hopOn 0 x) = qmulK (Q x) ⟨p, q, 0, 0⟩) :
    recordK 0 Q x = qmulK ⟨2 * p, -(2 * q), 0, 0⟩ (Q x) := by
  obtain ⟨u0, _, _⟩ := the_three_units (K := K)
  simp only [recordK]
  rw [hb, ho]
  ext <;> simp only [plusK, minusK, sideK, qmulK, u0] <;> ring

theorem a_record_along_the_second_axis_on_a_wave_with_parts_in_a_ring (Q : V3 → NumK K) (x : V3)
    (p q : K) (hb : Q (hopBack 1 x) = qmulK (Q x) ⟨p, -q, 0, 0⟩)
    (ho : Q (hopOn 1 x) = qmulK (Q x) ⟨p, q, 0, 0⟩) :
    recordK 1 Q x = qmulK ⟨2 * p, 0, -(2 * q), 0⟩ (Q x) := by
  obtain ⟨_, u1, _⟩ := the_three_units (K := K)
  simp only [recordK]
  rw [hb, ho]
  ext <;> simp only [plusK, minusK, sideK, qmulK, u1] <;> ring

theorem a_record_along_the_third_axis_on_a_wave_with_parts_in_a_ring (Q : V3 → NumK K) (x : V3)
    (p q : K) (hb : Q (hopBack 2 x) = qmulK (Q x) ⟨p, -q, 0, 0⟩)
    (ho : Q (hopOn 2 x) = qmulK (Q x) ⟨p, q, 0, 0⟩) :
    recordK 2 Q x = qmulK ⟨2 * p, 0, 0, -(2 * q)⟩ (Q x) := by
  obtain ⟨_, _, u2⟩ := the_three_units (K := K)
  simp only [recordK]
  rw [hb, ho]
  ext <;> simp only [plusK, minusK, sideK, qmulK, u2] <;> ring

theorem the_product_with_parts_in_a_ring_goes_in_any_grouping (a b c : NumK K) :
    qmulK (qmulK a b) c = qmulK a (qmulK b c) := by
  ext <;> simp only [qmulK] <;> ring

theorem three_records_on_a_wave_with_parts_in_a_ring (Q : V3 → NumK K) (p1 q1 p2 q2 p3 q3 : K)
    (h0b : ∀ y, Q (hopBack 0 y) = qmulK (Q y) ⟨p1, -q1, 0, 0⟩)
    (h0o : ∀ y, Q (hopOn 0 y) = qmulK (Q y) ⟨p1, q1, 0, 0⟩)
    (h1b : ∀ y, Q (hopBack 1 y) = qmulK (Q y) ⟨p2, -q2, 0, 0⟩)
    (h1o : ∀ y, Q (hopOn 1 y) = qmulK (Q y) ⟨p2, q2, 0, 0⟩)
    (h2b : ∀ y, Q (hopBack 2 y) = qmulK (Q y) ⟨p3, -q3, 0, 0⟩)
    (h2o : ∀ y, Q (hopOn 2 y) = qmulK (Q y) ⟨p3, q3, 0, 0⟩) (x : V3) :
    runK [0, 1, 2] Q x
      = qmulK ⟨2 * p3, 0, 0, -(2 * q3)⟩
          (qmulK ⟨2 * p2, 0, -(2 * q2), 0⟩ (qmulK ⟨2 * p1, -(2 * q1), 0, 0⟩ (Q x))) := by
  have r0 : ∀ y, recordK 0 Q y = qmulK ⟨2 * p1, -(2 * q1), 0, 0⟩ (Q y) := fun y =>
    a_record_along_the_first_axis_on_a_wave_with_parts_in_a_ring Q y p1 q1 (h0b y) (h0o y)
  have r1 : ∀ y, recordK 1 (recordK 0 Q) y
      = qmulK ⟨2 * p2, 0, -(2 * q2), 0⟩ (qmulK ⟨2 * p1, -(2 * q1), 0, 0⟩ (Q y)) := by
    intro y
    have hb : recordK 0 Q (hopBack 1 y) = qmulK (recordK 0 Q y) ⟨p2, -q2, 0, 0⟩ := by
      rw [r0 (hopBack 1 y), r0 y, h1b y, the_product_with_parts_in_a_ring_goes_in_any_grouping]
    have ho : recordK 0 Q (hopOn 1 y) = qmulK (recordK 0 Q y) ⟨p2, q2, 0, 0⟩ := by
      rw [r0 (hopOn 1 y), r0 y, h1o y, the_product_with_parts_in_a_ring_goes_in_any_grouping]
    rw [a_record_along_the_second_axis_on_a_wave_with_parts_in_a_ring (recordK 0 Q) y p2 q2 hb ho,
      r0 y]
  have hb : recordK 1 (recordK 0 Q) (hopBack 2 x)
      = qmulK (recordK 1 (recordK 0 Q) x) ⟨p3, -q3, 0, 0⟩ := by
    rw [r1 (hopBack 2 x), r1 x, h2b x, the_product_with_parts_in_a_ring_goes_in_any_grouping,
      the_product_with_parts_in_a_ring_goes_in_any_grouping]
  have ho : recordK 1 (recordK 0 Q) (hopOn 2 x)
      = qmulK (recordK 1 (recordK 0 Q) x) ⟨p3, q3, 0, 0⟩ := by
    rw [r1 (hopOn 2 x), r1 x, h2o x, the_product_with_parts_in_a_ring_goes_in_any_grouping,
      the_product_with_parts_in_a_ring_goes_in_any_grouping]
  show recordK 2 (recordK 1 (recordK 0 Q)) x = _
  rw [a_record_along_the_third_axis_on_a_wave_with_parts_in_a_ring (recordK 1 (recordK 0 Q)) x p3 q3
    hb ho, r1 x]

theorem three_one_axis_turns_in_a_row_with_parts_in_a_ring_have_the_published_coefficients
    (p1 q1 p2 q2 p3 q3 : K) :
    qmulK (⟨p3, 0, 0, -q3⟩ : NumK K) (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p1, -q1, 0, 0⟩)
        = ⟨p1 * p2 * p3 - q1 * q2 * q3, -(q1 * p2 * p3 + p1 * q2 * q3),
            -(p1 * q2 * p3 - q1 * p2 * q3), -(p1 * p2 * q3 + q1 * q2 * p3)⟩
      ∧ qmulK (⟨p1, -q1, 0, 0⟩ : NumK K) (qmulK ⟨p2, 0, -q2, 0⟩ ⟨p3, 0, 0, -q3⟩)
        = ⟨p1 * p2 * p3 + q1 * q2 * q3, -(q1 * p2 * p3 - p1 * q2 * q3),
            -(p1 * q2 * p3 + q1 * p2 * q3), -(p1 * p2 * q3 - q1 * q2 * p3)⟩ := by
  constructor <;> ext <;> simp only [qmulK] <;> ring

theorem reading_whole_parts_keeps_the_product (a b : Num4) :
    (ofWhole (qmul a b) : NumK K) = qmulK (ofWhole a) (ofWhole b) := by
  ext <;> simp only [ofWhole, qmul, qmulK] <;> push_cast <;> ring

theorem reading_whole_parts_keeps_the_sum (a b : Num4) :
    (ofWhole (numPlus a b) : NumK K) = plusK (ofWhole a) (ofWhole b) := by
  ext <;> simp only [ofWhole, numPlus, plusK] <;> push_cast <;> ring

theorem reading_whole_parts_keeps_the_difference (a b : Num4) :
    (ofWhole (numMinus a b) : NumK K) = minusK (ofWhole a) (ofWhole b) := by
  ext <;> simp only [ofWhole, numMinus, minusK] <;> push_cast <;> ring

theorem reading_whole_parts_keeps_the_side_map_of_the_first_axis (q : Num4) :
    (ofWhole (sideOf 0 q) : NumK K) = sideK 0 (ofWhole q) := by
  obtain ⟨w0, _, _⟩ := the_three_axis_units
  obtain ⟨u0, _, _⟩ := the_three_units (K := K)
  ext <;> simp only [ofWhole, sideOf, sideK, qmul, qmulK, w0, u0] <;> push_cast <;> ring

theorem reading_whole_parts_keeps_the_side_map_of_the_second_axis (q : Num4) :
    (ofWhole (sideOf 1 q) : NumK K) = sideK 1 (ofWhole q) := by
  obtain ⟨_, w1, _⟩ := the_three_axis_units
  obtain ⟨_, u1, _⟩ := the_three_units (K := K)
  ext <;> simp only [ofWhole, sideOf, sideK, qmul, qmulK, w1, u1] <;> push_cast <;> ring

theorem reading_whole_parts_keeps_the_side_map_of_the_third_axis (q : Num4) :
    (ofWhole (sideOf 2 q) : NumK K) = sideK 2 (ofWhole q) := by
  obtain ⟨_, _, w2⟩ := the_three_axis_units
  obtain ⟨_, _, u2⟩ := the_three_units (K := K)
  ext <;> simp only [ofWhole, sideOf, sideK, qmul, qmulK, w2, u2] <;> push_cast <;> ring

theorem on_whole_numbers_the_rule_with_parts_in_a_ring_is_the_typed_rule (Q : V3 → Num4) (x : V3) :
    recordK 0 (fun y => (ofWhole (Q y) : NumK K)) x = ofWhole (recordF 0 Q x)
      ∧ recordK 1 (fun y => (ofWhole (Q y) : NumK K)) x = ofWhole (recordF 1 Q x)
      ∧ recordK 2 (fun y => (ofWhole (Q y) : NumK K)) x = ofWhole (recordF 2 Q x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [recordK, recordF, reading_whole_parts_keeps_the_sum,
      reading_whole_parts_keeps_the_difference,
      reading_whole_parts_keeps_the_side_map_of_the_first_axis,
      reading_whole_parts_keeps_the_side_map_of_the_second_axis,
      reading_whole_parts_keeps_the_side_map_of_the_third_axis]

end APFPaper6.TurnRuleK
