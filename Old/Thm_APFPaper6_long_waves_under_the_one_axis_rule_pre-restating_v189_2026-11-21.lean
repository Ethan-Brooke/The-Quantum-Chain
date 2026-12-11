/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_long_waves_under_the_one_axis_rule
title: With three directions, under the one-axis rule three records carry a ramp of a two-part number along its direction at exactly a third of a hop a record, the table keeps every pair number at four a record, and two-part numbers obey the stripe law
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_OneAxisRule; Def_APFPaper6_CornerEveryRecord (pass 69); Def_APFPaper6_LongWaves3
 (pass 65). The author's ruling of 2026-11-19 13:31 HST and his "Proceed" of 13:35 HST.
consumes_inputs: none.
statement: (the_one_axis_table_is_the_corners_onto_the_next_axis) the table written out is the one whose
 corners carry the numbers of pass 69. (the_one_axis_table_keeps_every_pair_number) for any two patterns
 of six numbers it multiplies the pair number by four. (the_one_axis_table_doubles_the_long_waves) it
 doubles every long wave of pass 65. (a_long_wave_totals_six_times_its_two_part_number) the six numbers
 of a long wave total six times the two-part number laid on the first axis.
 (one_record_of_a_ramp_of_a_two_part_number, a_second_record_of_the_ramp,
 a_third_record_brings_the_ramp_back, three_records_carry_a_ramp_of_a_two_part_number) three records of
 the rule on a ramp of a two-part number give eight times the ramp with its level lowered by the sum of
 the four squares. (a_rampX_lowered_is_the_ramp_moved_along_its_direction) a ramp lowered by that sum
 squared is the ramp moved one whole direction along. So a ramp moves a length of that sum in three
 times as many records: a third of a hop a record. (the_stripe_law_for_two_part_numbers) for two such
 numbers, twice the pair number squared is the product of the weights and the product of the directions:
 strength squared is a half of one and the cosine of the angle between the directions.
reading: with one two-part number at a place, as ruled at 13:31 HST, the rate and the stripe law of pass
 65 hold of the one-axis rule, for the two-part number itself. The direction of a two-part number is the
 direction its ramp moves.
not_claimed: that the one-axis rule is the rule (this seat's step); the order of the axes (put in by
 hand); a wave of a set length (by machine the error is first order for this order of the axes and second
 order if the axes are taken there and back); the same started on the second or third axis.
-/
import Definitions.Def_APFPaper6_OneAxisRule
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_one_axis_table_is_the_corners_onto_the_next_axis (x : Headings6) :
    (tableStep3N x).py = nadd (qmul (cornerNumN Heading.px Heading.py) x.px)
        (qmul (cornerNumN Heading.mx Heading.py) x.mx) ∧
      (tableStep3N x).my = nadd (qmul (cornerNumN Heading.px Heading.my) x.px)
        (qmul (cornerNumN Heading.mx Heading.my) x.mx) ∧
      (tableStep3N x).pz = nadd (qmul (cornerNumN Heading.py Heading.pz) x.py)
        (qmul (cornerNumN Heading.my Heading.pz) x.my) ∧
      (tableStep3N x).mz = nadd (qmul (cornerNumN Heading.py Heading.mz) x.py)
        (qmul (cornerNumN Heading.my Heading.mz) x.my) ∧
      (tableStep3N x).px = nadd (qmul (cornerNumN Heading.pz Heading.px) x.pz)
        (qmul (cornerNumN Heading.mz Heading.px) x.mz) ∧
      (tableStep3N x).mx = nadd (qmul (cornerNumN Heading.pz Heading.mx) x.pz)
        (qmul (cornerNumN Heading.mz Heading.mx) x.mz) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tableStep3N, cornerNumN, cornerNum, axisOf, headVec, dot, cross, along]

theorem the_one_axis_table_keeps_every_pair_number (x y : Headings6) :
    h6pair (tableStep3N x) (tableStep3N y) = nscale 4 (h6pair x y) := by
  simp only [h6pair, tableStep3N, qmul, qconj, nadd, nscale]
  congr 1 <;> ring

theorem the_one_axis_table_doubles_the_long_waves (a b c d : ℤ) :
    tableStep3N (wave3 a b c d) = h6scale 2 (wave3 a b c d) := by
  ext <;> simp only [tableStep3N, qmul, nadd, wave3, h6scale, nscale] <;> ring

theorem a_long_wave_totals_six_times_its_two_part_number (a b c d : ℤ) :
    h6sum (wave3 a b c d) = nscale 6 (h6sum (onFirstAxis a b c d)) := by
  simp only [h6sum, wave3, onFirstAxis, nadd, nscale]
  congr 1 <;> ring

theorem one_record_of_a_ramp_of_a_two_part_number (a b c d β : ℤ) :
    fieldStep3N (rampX a b c d β) = afterOneRecord a b c d β := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, rampX, onFirstAxis, afterOneRecord, wave3, waveDir3, dot, qmul,
      nadd, h6scale, nscale] <;>
    ring

theorem a_second_record_of_the_ramp (a b c d β : ℤ) :
    fieldStep3N (afterOneRecord a b c d β) = afterTwoRecords a b c d β := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, afterOneRecord, afterTwoRecords, wave3, waveDir3, dot, qmul,
      nadd, nscale] <;>
    ring

theorem a_third_record_brings_the_ramp_back (a b c d β : ℤ) (x : V3) :
    fieldStep3N (afterTwoRecords a b c d β) x =
      h6scale 8 (rampX a b c d (β - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) x) := by
  ext <;>
    simp only [fieldStep3N, tableStep3N, rampX, onFirstAxis, afterTwoRecords, wave3, waveDir3, dot, qmul,
      nadd, h6scale, nscale] <;>
    ring

theorem three_records_carry_a_ramp_of_a_two_part_number (a b c d β : ℤ) (x : V3) :
    fieldStep3N (fieldStep3N (fieldStep3N (rampX a b c d β))) x =
      h6scale 8 (rampX a b c d (β - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) x) := by
  rw [one_record_of_a_ramp_of_a_two_part_number, a_second_record_of_the_ramp]
  exact a_third_record_brings_the_ramp_back a b c d β x

theorem a_rampX_lowered_is_the_ramp_moved_along_its_direction (a b c d β : ℤ) (x : V3) :
    rampX a b c d (β - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) x =
      rampX a b c d β ⟨x.x - (waveDir3 a b c d).x, x.y - (waveDir3 a b c d).y,
        x.z - (waveDir3 a b c d).z⟩ := by
  ext <;> simp only [rampX, onFirstAxis, waveDir3, dot, h6scale, nscale] <;> ring

theorem the_stripe_law_for_two_part_numbers (a b c d e f g h : ℤ) :
    2 * ((h6pair (onFirstAxis a b c d) (onFirstAxis e f g h)).r ^ 2 +
          (h6pair (onFirstAxis a b c d) (onFirstAxis e f g h)).x ^ 2) =
      h6weight (onFirstAxis a b c d) * h6weight (onFirstAxis e f g h) +
        dot (waveDir3 a b c d) (waveDir3 e f g h) := by
  simp only [h6pair, h6weight, weight, onFirstAxis, waveDir3, dot, qmul, qconj, nadd]
  ring

end APFPaper6.TurnRule3
