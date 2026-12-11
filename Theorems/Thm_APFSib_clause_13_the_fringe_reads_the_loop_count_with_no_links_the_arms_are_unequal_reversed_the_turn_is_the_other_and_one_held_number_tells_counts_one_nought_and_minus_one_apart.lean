/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_clause_13_the_fringe_reads_the_loop_count_with_no_links_the_arms_are_unequal_reversed_the_turn_is_the_other_and_one_held_number_tells_counts_one_nought_and_minus_one_apart
title: K3's clause 13, its recombining half, against the loop count. The class (1, 0) recombining word of this seat's file of 15:48, run through no links and through the tube form reversed. With no links its arms are 3 and -i, of unequal size, and its fringe number is 3i; under the tube form they are 2 + i and -1 - 2i and the number is i(3 + 4i); reversed, 2 - i and 1 - 2i and i(3 - 4i). So the fringe number is i(3 + 4si) for loop count s on the even squares, and one held number of weight ten leaves nought, thirty-two and sixty-four under the three
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 15:35 Pacific: "Recombination sounds like gauge. We have a ton of holonomy
 work also if that's of use. Proceed."; 15:54: "Proceed". This seat's file of 15:48 and its script of 16:05 (every
 path of the word is a closed loop at the place; each part's arm is a sum over the loop counts the paths enclose).
 The builder's pass 249 (tubeFormLinks, the tube form's loop counts) and the loop count of pass 238.
status: Theorems about the SUPPLIED world of record, one way, under three patterns of links. No declared input is
 used. Nothing is derived from the inputs. Nothing here certifies a physical interface.
statement: in words.
 1. With no links, the recombining word takes a number held at (1, 0, 0) to the place alone, with part
    3A - iB; with the tube form reversed, (2 - i)A + (1 - 2i)B. (Under the tube form, (2 + i)A + (-1 - 2i)B, by the
    file of 15:48.)
 2. Their record weights are 9|A|^2 + |B|^2 + 2 Re(3i A conj B) and 5(|A|^2 + |B|^2) + 2 Re((4 + 3i) A conj B).
 3. No links leave loop count nought on every square; the reversed tube form leaves the tube form's with the
    opposite sign.
 4. The held number (1, 2, 2, 1), of weight ten, leaves nought under the tube form, thirty-two with no links and
    sixty-four with the tube form reversed.
 5. The three fringe numbers are i(3 + 4si) for s = 1, 0, -1. The arms have equal size for s = 1 and -1, not for
    s = 0.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFSib_clause_13_the_recombining_half_under_the_tube_form_at_every_class_a_word_brings_a_places_two_parts_together_through_arms_of_equal_size_so_their_relative_turn_shows_as_a_full_fringe
import Definitions.Def_APFSib_NoLinksTheTubeFormReversedAndClassOneNoughtsRecombiningWord

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm APFSib.TubeLoops

namespace APFSib.Flux

theorem six_ticks_none_from_1_0_0_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough noLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, noLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_none_from_1_0_0_at_m1_0_m2 (v : Num4) :
    sixTicksThrough noLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, noLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_none_from_1_0_0_at_m1_m2_0 (v : Num4) :
    sixTicksThrough noLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, noLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_none_from_1_0_0_at_m1_0_0 (v : Num4) :
    sixTicksThrough noLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, noLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_rev_from_1_0_0_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough reversedTubeLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, reversedTubeLinks, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_rev_from_1_0_0_at_m1_0_m2 (v : Num4) :
    sixTicksThrough reversedTubeLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -v.r + v.x + v.y - v.z, -v.r - v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, reversedTubeLinks, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_rev_from_1_0_0_at_m1_m2_0 (v : Num4) :
    sixTicksThrough reversedTubeLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, reversedTubeLinks, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_rev_from_1_0_0_at_m1_0_0 (v : Num4) :
    sixTicksThrough reversedTubeLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, reversedTubeLinks, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_none_from_1_0_0_at_0_m1_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough noLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v)
      ⟨0, -1, -1⟩) = ⟨3 * v.r + v.z, 3 * v.x - v.y, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, noLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_ticks_none_from_1_0_0_at_m1_m2_m2, six_ticks_none_from_1_0_0_at_m1_0_m2, six_ticks_none_from_1_0_0_at_m1_m2_0,
    six_ticks_none_from_1_0_0_at_m1_0_0]
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_none_from_0_m1_m1_at_1_0_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough noLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, -1, -1⟩ v) ⟨1, 0, 0⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, noLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem nine_rev_from_1_0_0_at_0_m1_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough reversedTubeLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v)
      ⟨0, -1, -1⟩) = ⟨2 * v.r + v.x + v.y + 2 * v.z, -v.r + 2 * v.x - 2 * v.y + v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, reversedTubeLinks, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_ticks_rev_from_1_0_0_at_m1_m2_m2, six_ticks_rev_from_1_0_0_at_m1_0_m2, six_ticks_rev_from_1_0_0_at_m1_m2_0,
    six_ticks_rev_from_1_0_0_at_m1_0_0]
  simp only [iPow_zero, iPow_neg_one,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_rev_from_0_m1_m1_at_1_0_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough reversedTubeLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, -1, -1⟩ v)
      ⟨1, 0, 0⟩) = ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, reversedTubeLinks, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

/-- With no links, the recombining word takes a number held at (1, 0, 0) to the place alone. -/
theorem with_no_links_the_recombining_word_brings_the_two_parts_together (v : Num4) :
    runThrough noLinks recombiningWord (onlyAt ⟨1, 0, 0⟩ v) =
      onlyAt ⟨1, 0, 0⟩ ⟨3 * v.r + v.z, 3 * v.x - v.y, 0, 0⟩ := by
  simp only [recombiningWord, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_none_from_1_0_0_at_0_m1_m1, three_none_from_0_m1_m1_at_1_0_0]
  congr 1
  ext <;> simp

/-- With the tube form reversed, likewise. -/
theorem with_the_tube_form_reversed_the_recombining_word_brings_the_two_parts_together (v : Num4) :
    runThrough reversedTubeLinks recombiningWord (onlyAt ⟨1, 0, 0⟩ v) =
      onlyAt ⟨1, 0, 0⟩ ⟨2 * v.r + v.x + v.y + 2 * v.z, -v.r + 2 * v.x - 2 * v.y + v.z, 0, 0⟩ := by
  simp only [recombiningWord, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_rev_from_1_0_0_at_0_m1_m1, three_rev_from_0_m1_m1_at_1_0_0]
  congr 1
  ext <;> simp

open Complex in
/-- As complex numbers: with no links the arms are 3 and -i, of unequal size. -/
theorem with_no_links_the_arms_are_three_and_minus_i (v : Num4) :
    APFSib.Place.cpart (⟨3 * v.r + v.z, 3 * v.x - v.y, 0, 0⟩ : Num4) 0 =
      3 * APFSib.Place.cpart v 0 + (-I) * APFSib.Place.cpart v 1 := by
  apply Complex.ext <;> simp [APFSib.Place.cpart]
  ring

open Complex in
/-- With the tube form reversed the arms are 2 - i and 1 - 2i, of equal size. -/
theorem with_the_tube_form_reversed_the_arms_are_two_minus_i_and_one_minus_two_i (v : Num4) :
    APFSib.Place.cpart (⟨2 * v.r + v.x + v.y + 2 * v.z, -v.r + 2 * v.x - 2 * v.y + v.z, 0, 0⟩ : Num4) 0 =
      (2 - I) * APFSib.Place.cpart v 0 + (1 - 2 * I) * APFSib.Place.cpart v 1 := by
  apply Complex.ext <;> simp [APFSib.Place.cpart] <;> ring

open Complex in
/-- With no links the record weight is 9|A|^2 + |B|^2 + 2 Re(3i A conj B). -/
theorem with_no_links_the_record_weight (v : Num4) :
    recordWeightAt noLinks recombiningWord true ⟨1, 0, 0⟩ v =
      9 * normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1) +
        2 * ((3 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re := by
  unfold recordWeightAt
  rw [with_no_links_the_recombining_word_brings_the_two_parts_together]
  simp [onlyAt, APFPaper6.MarkWorld.partOn, weight, APFSib.Place.cpart, normSq_apply]
  ring

open Complex in
/-- With the tube form reversed the record weight is 5(|A|^2 + |B|^2) + 2 Re((4 + 3i) A conj B). -/
theorem with_the_tube_form_reversed_the_record_weight (v : Num4) :
    recordWeightAt reversedTubeLinks recombiningWord true ⟨1, 0, 0⟩ v =
      5 * (normSq (APFSib.Place.cpart v 0) + normSq (APFSib.Place.cpart v 1)) +
        2 * ((4 + 3 * I) * APFSib.Place.cpart v 0 * (starRingEnd ℂ) (APFSib.Place.cpart v 1)).re := by
  unfold recordWeightAt
  rw [with_the_tube_form_reversed_the_recombining_word_brings_the_two_parts_together]
  simp [onlyAt, APFPaper6.MarkWorld.partOn, weight, APFSib.Place.cpart, normSq_apply]
  ring

/-- The loop counts: no links leave nought on every square, and the reversed tube form the tube form's with the
opposite sign. -/
theorem the_loop_counts_of_the_two_patterns (k k' : Fin 3) (q : V3) :
    APFOne.Quarter.loopCount noLinks k k' q = 0 ∧
      APFOne.Quarter.loopCount reversedTubeLinks k k' q = -APFOne.Quarter.loopCount tubeFormLinks k k' q := by
  constructor
  · simp [APFOne.Quarter.loopCount, noLinks]
  · simp only [APFOne.Quarter.loopCount, reversedTubeLinks]
    ring

/-- The same held number, of weight ten, leaves three different record weights under the three patterns: nought
under the tube form, thirty-two with no links, sixty-four with the tube form reversed. So the record tells the
loop count of the even squares, one, nought or minus one. -/
theorem one_held_number_reads_the_loop_count_of_the_even_squares :
    weight (⟨1, 2, 2, 1⟩ : Num4) = 10 ∧
    recordWeightAt tubeFormLinks recombiningWord true ⟨1, 0, 0⟩ ⟨1, 2, 2, 1⟩ = 0 ∧
    recordWeightAt noLinks recombiningWord true ⟨1, 0, 0⟩ ⟨1, 2, 2, 1⟩ = 32 ∧
    recordWeightAt reversedTubeLinks recombiningWord true ⟨1, 0, 0⟩ ⟨1, 2, 2, 1⟩ = 64 := by
  refine ⟨by simp [weight], ?_, ?_, ?_⟩
  · unfold recombiningWord
    rw [the_class_one_nought_record_weight_is_a_fringe]; simp [weight]
  · unfold recordWeightAt
    rw [with_no_links_the_recombining_word_brings_the_two_parts_together]
    simp [onlyAt, APFPaper6.MarkWorld.partOn, weight]
  · unfold recordWeightAt
    rw [with_the_tube_form_reversed_the_recombining_word_brings_the_two_parts_together]
    simp [onlyAt, APFPaper6.MarkWorld.partOn, weight]

open Complex in
/-- The fringe number at (1, 0, 0) is i(3 + 4si) for loop count s = 1, 0, -1 on the even squares: i(3 + 4i), 3i and
i(3 - 4i). Its size is five for s = 1 and -1, where the two arms are equal, and three for s = 0. -/
theorem the_fringe_number_is_i_times_three_plus_four_i_times_the_loop_count :
    (-4 + 3 * I : ℂ) = I * (3 + 4 * (1 : ℤ) * I) ∧ (3 * I : ℂ) = I * (3 + 4 * (0 : ℤ) * I) ∧
      (4 + 3 * I : ℂ) = I * (3 + 4 * (-1 : ℤ) * I) ∧
      normSq (2 + I : ℂ) = normSq (-1 - 2 * I : ℂ) ∧ normSq (2 - I : ℂ) = normSq (1 - 2 * I : ℂ) ∧
      normSq (3 : ℂ) ≠ normSq (-I : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; ring_nf; simp [I_sq]; ring
  · push_cast; ring
  · push_cast; ring_nf; simp [I_sq]; ring
  · simp [normSq_apply]; norm_num
  · simp [normSq_apply]; norm_num
  · simp [normSq_apply]; norm_num

end APFSib.Flux
