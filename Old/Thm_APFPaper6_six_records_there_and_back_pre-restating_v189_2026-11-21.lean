/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_six_records_there_and_back
title: With the axes taken there and back, six records carry a ramp of a two-part number along its direction, exactly: a third of a hop a record
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_ThereAndBackStages; Def_APFPaper6_ThereAndBack (pass 75); Def_APFPaper6_OneAxisRule
 (pass 74). The author's "Proceed" of 2026-11-19 14:47 HST. Pass 75 left this by machine only: a proof in
 one piece ran past the checker's allowance. Here it is proved one record at a time.
consumes_inputs: none.
statement: (the_first_record_there_and_back ... the_sixth_record_goes_straight_on) each of the six records,
 on the rising pattern the record before left, gives the next rising pattern with the same rise and the
 next fixed pattern laid on it. (six_records_there_and_back_carry_a_ramp_of_a_two_part_number) six
 records, next, next, straight on, before, before, straight on, on a ramp of a two-part number on the
 first axis, give sixteen times the same ramp with its level lowered by twice the sum of the four
 squares. (six_records_there_and_back_are_three_records_round_twice) four times what six records there
 and back give is eight times what three records round and round give of the ramp with its level already
 lowered once by that sum: the same number of hops in the same number of records.
reading: the ramp's direction has the sum of the four squares for its length, so lowering the level by
 that sum is the ramp moved one hop along its direction (pass 74,
 a_rampX_lowered_is_the_ramp_moved_along_its_direction, said of the square of the sum and a whole
 direction). Six records, two hops: a third of a hop a record.
not_claimed: that the axes are taken there and back; a wave of a set length; anything about what is
 carried between the first record and the sixth beyond the six stage theorems.
-/
import Definitions.Def_APFPaper6_ThereAndBackStages
import Theorems.Thm_APFPaper6_long_waves_under_the_one_axis_rule
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_first_record_there_and_back (a b c d β : ℤ) :
    fieldStep3N (rampX a b c d β) =
      rising (thereBackPattern1 a b c d) (thereBackLaid1 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, rising, rampX, onFirstAxis, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern1, thereBackLaid1] <;>
    ring

theorem the_second_record_there_and_back (a b c d β : ℤ) :
    fieldStep3N (rising (thereBackPattern1 a b c d) (thereBackLaid1 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern2 a b c d) (thereBackLaid2 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, rising, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern2, thereBackLaid2, thereBackPattern1, thereBackLaid1] <;>
    ring

theorem the_third_record_goes_straight_on (a b c d β : ℤ) :
    fieldStep3S (rising (thereBackPattern2 a b c d) (thereBackLaid2 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern2 a b c d) (thereBackLaid3 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3S, rising, waveDir3, dot, nadd, h6add, h6scale, nscale, thereBackPattern2, thereBackLaid3, thereBackLaid2] <;>
    ring

theorem the_fourth_record_turns_back (a b c d β : ℤ) :
    fieldStep3P (rising (thereBackPattern2 a b c d) (thereBackLaid3 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern4 a b c d) (thereBackLaid4 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, rising, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern4, thereBackLaid4, thereBackPattern2, thereBackLaid3] <;>
    ring

theorem the_fifth_record_brings_the_pattern_home (a b c d β : ℤ) :
    fieldStep3P (rising (thereBackPattern4 a b c d) (thereBackLaid4 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern5 a b c d) (thereBackLaid5 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, rising, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern5, thereBackLaid5, thereBackPattern4, thereBackLaid4] <;>
    ring

theorem the_sixth_record_goes_straight_on (a b c d β : ℤ) :
    fieldStep3S (rising (thereBackPattern5 a b c d) (thereBackLaid5 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern5 a b c d) (thereBackLaid6 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3S, rising, waveDir3, dot, nadd, h6add, h6scale, nscale, thereBackPattern5, thereBackLaid6, thereBackLaid5] <;>
    ring

theorem six_records_there_and_back_carry_a_ramp_of_a_two_part_number (a b c d β : ℤ) (x : V3) :
    fieldStep3S (fieldStep3P (fieldStep3P (fieldStep3S (fieldStep3N (fieldStep3N (rampX a b c d β)))))) x =
      h6scale 16 (rampX a b c d (β - 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) x) := by
  rw [the_first_record_there_and_back, the_second_record_there_and_back,
    the_third_record_goes_straight_on, the_fourth_record_turns_back,
    the_fifth_record_brings_the_pattern_home, the_sixth_record_goes_straight_on]
  ext <;>
    simp only [rising, thereBackPattern5, thereBackLaid6, rampX, onFirstAxis, waveDir3, dot, nadd,
      h6add, h6scale, nscale] <;>
    ring

theorem six_records_there_and_back_are_three_records_round_twice (a b c d β : ℤ) (x : V3) :
    h6scale 4
        (fieldStep3S (fieldStep3P (fieldStep3P (fieldStep3S (fieldStep3N (fieldStep3N
          (rampX a b c d β)))))) x) =
      h6scale 8 (fieldStep3N (fieldStep3N (fieldStep3N
        (rampX a b c d (β - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))))) x) := by
  rw [six_records_there_and_back_carry_a_ramp_of_a_two_part_number,
    three_records_carry_a_ramp_of_a_two_part_number]
  ext <;> simp only [rampX, onFirstAxis, waveDir3, dot, h6scale, nscale] <;> ring

end APFPaper6.TurnRule3
