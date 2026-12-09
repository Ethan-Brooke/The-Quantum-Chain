/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_every_place_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_z_so_two_record_weights_tell_every_two_numbers_of_repeats_apart
title: Clause 13's loop half through the tie at every place of the world of record under the tube form. At every place a joint word, the first way's word at the place or its mirror and the tie's making there on opposite sides, turns its two branches by turns of size squared 160 whose ratio is i z or its conjugate; so after j repeats from six held, two of the sixteen record weights at the place stand in the ratio 5/9 (1 - Re (i z)^j), distinct for distinct j and coming near every value from nought to ten ninths
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 17:58 Pacific: "You pick - proceed". Row 64 (pass 253, at the
 origin), matched by Sib at 17:44, and its lemmas, used as they stand. Pass 251 (both ways' words at one place act
 column by column; six ticks at every place act by their class's matrix; a word moved by an even step acts by the
 same matrix). Sib's nine and three ticks and her runThrough lemmas. This seat's scripts of passes 253 and 255,
 and of pass 256, which generated the reads written out here.
status: Theorems about the SUPPLIED world of record under the tube form, both ways at one place. Nothing is derived
 from the inputs.
statement: in words.
 1. At the class places (1, 0, 0), (0, 1, 0) and (1, 1, 0), six ticks, nine ticks, three ticks and six ticks are
    written out between the places the word passes; so the first way's word acts at each class place by its
    matrix, and at the origin by row 64's.
 2. The word moved by a step whose first coordinate is even is the word at the moved place; so at every place the
    first way's word acts by its class's matrix, and both ways' words act on the joint there by two matrices.
 3. At every place, on a joint held on the two opposite corners: where the first coordinate is even, one repeat
    leaves (with, against) = s ((-12 - 4i) (with, against) + (-12 + 4i) (against, with)) and (against, with) =
    s (12 - 4i) (against, with); where it is odd, (with, against) = s (-12 + 4i) (with, against) and
    (against, with) = s ((12 - 4i) (with, against) + (12 + 4i) (against, with)); s is the place's sign, and the
    corners with both ways on one side are nought.
 4. The four turns have size squared 160; 12 - 4i is i z times -12 - 4i, and 12 + 4i is the conjugate of i z
    times -12 + 4i.
 5. From six held on the corner the place's branch leaves, the corners after j repeats are written out; the
    record weight on the other corner over the one on the held corner is 5/9 (1 - Re (i z)^j).
 6. Distinct numbers of repeats leave the two weights in distinct ratios, and the ratio comes near every value from
    nought to ten ninths at any fineness.
 7. The theorem of the file joins 2 to 6 at every place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here says a weight or a ratio
 is a probability. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesLoopAtEveryPlaceUnderTheTubeFormTheWordAtEachPlaceItsMatrixTheRepeatTheSignAndSixHeld
import Theorems.Thm_APFOne_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_times_the_three_four_five_turn_so_two_record_weights_tell_every_two_numbers_of_repeats_apart

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TieEvery
theorem six_from_1_0_0_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_0_0_at_m1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_m1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_0_0_at_0_m1_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v)
      ⟨0, -1, -1⟩) = ⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_m1_m2_m2, six_from_1_0_0_at_m1_m2_0, six_from_1_0_0_at_m1_0_m2, six_from_1_0_0_at_m1_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_0_m1_m1_at_1_0_m2 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, -1, -1⟩ v)
      ⟨1, 0, -2⟩) = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem six_from_1_0_m2_at_1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -2⟩ v) ⟨1, 0, 0⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_1_0_at_2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, 1, 2⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_2_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, 3, 0⟩ = ⟨-2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_2_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, 3, 2⟩ = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_0_1_0_at_1_2_1 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v)
      ⟨1, 2, 1⟩) = ⟨0, 0, -2 * v.r - v.x + v.y + 2 * v.z, v.r - 2 * v.x - 2 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_2_1_0, six_from_0_1_0_at_2_1_2, six_from_0_1_0_at_2_3_0, six_from_0_1_0_at_2_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_1_2_1_at_0_1_2 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨1, 2, 1⟩ v)
      ⟨0, 1, 2⟩) = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem six_from_0_1_2_at_0_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 2⟩ v) ⟨0, 1, 0⟩ = ⟨2 * v.z, -2 * v.y, v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, -1, -2⟩ = ⟨0, 0, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, -1, 0⟩ = ⟨0, 0, -2 * v.x + 2 * v.y, 2 * v.r + 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, -2⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_1_0_at_0_0_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v)
      ⟨0, 0, -1⟩) = ⟨v.r + 2 * v.x - 2 * v.y - v.z, -2 * v.r + v.x + v.y - 2 * v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_m1_m1_m2, six_from_1_1_0_at_m1_m1_0, six_from_1_1_0_at_m1_1_m2, six_from_1_1_0_at_m1_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_0_0_m1_at_1_1_m2 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 0, -1⟩ v)
      ⟨1, 1, -2⟩) = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem six_from_1_1_m2_at_1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -2⟩ v) ⟨1, 1, 0⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring


theorem tieWordAt_class_10 : tieWordAt ⟨1, 0, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨0, -1, -1⟩ true] ++
    APFSib.Holonomy.threeTicks ++ [.make ⟨1, 0, -2⟩ true] ++ sixTickList := by
  simp [tieWordAt, vadd]

theorem the_first_ways_word_acts_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (tieWordAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = tieM10 *ᵥ cpart v := by
  rw [tieWordAt_class_10]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making,
    APFOne.TieLoop.runThrough_sixTickList]
  rw [nine_from_1_0_0_at_0_m1_m1, three_from_0_m1_m1_at_1_0_m2, six_from_1_0_m2_at_1_0_0]
  ext i
  fin_cases i <;> simp [cpart, tieM10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem tieWordAt_class_01 : tieWordAt ⟨0, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨1, 2, 1⟩ false] ++
    APFSib.Holonomy.threeTicks ++ [.make ⟨0, 1, 2⟩ false] ++ sixTickList := by
  simp [tieWordAt, vadd]

theorem the_first_ways_word_acts_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (tieWordAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = tieM01 *ᵥ cpart v := by
  rw [tieWordAt_class_01]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making,
    APFOne.TieLoop.runThrough_sixTickList]
  rw [nine_from_0_1_0_at_1_2_1, three_from_1_2_1_at_0_1_2, six_from_0_1_2_at_0_1_0]
  ext i
  fin_cases i <;> simp [cpart, tieM01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem tieWordAt_class_11 : tieWordAt ⟨1, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨0, 0, -1⟩ true] ++
    APFSib.Holonomy.threeTicks ++ [.make ⟨1, 1, -2⟩ true] ++ sixTickList := by
  simp [tieWordAt, vadd]

theorem the_first_ways_word_acts_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (tieWordAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = tieM11 *ᵥ cpart v := by
  rw [tieWordAt_class_11]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making,
    APFOne.TieLoop.runThrough_sixTickList]
  rw [nine_from_1_1_0_at_0_0_m1, three_from_0_0_m1_at_1_1_m2, six_from_1_1_m2_at_1_1_0]
  ext i
  fin_cases i <;> simp [cpart, tieM11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem tieWordAt_class_00 : tieWordAt ⟨0, 0, 0⟩ = APFOne.TieLoop.tieFirstWord := by
  simp [tieWordAt, vadd, APFOne.TieLoop.tieFirstWord]

theorem the_first_ways_word_acts_at_the_class_place_00 (v : Num4) :
    cpart (runThrough tubeFormLinks (tieWordAt ⟨0, 0, 0⟩) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      APFOne.TieLoop.tieFirstMat *ᵥ cpart v := by
  rw [tieWordAt_class_00]; exact APFOne.TieLoop.the_first_ways_word_acts_at_the_origin_by_its_matrix v

theorem moveWord_tieWordAt (c a : V3) (hx : a.x % 2 = 0) : moveWord a (tieWordAt c) = tieWordAt (vadd c a) := by
  have hp : (vadd c a).x % 2 = c.x % 2 := by simp only [vadd]; omega
  unfold tieWordAt
  rw [hp]
  have e : ∀ q : V3, vadd (vadd c q) a = vadd (vadd c a) q := fun q => by ext <;> simp only [vadd] <;> ring
  split_ifs <;> simp [moveWord, moveStep, APFSib.Holonomy.nineTicks, APFSib.Holonomy.threeTicks, sixTickList, e]

theorem the_tie_word_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (tieWordAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      tieMatAt p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
      show tieMatAt p = APFOne.TieLoop.tieFirstMat by simp [tieMatAt, byClass, hx, hy]]
    exact the_first_ways_word_acts_at_the_class_place_00 v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show tieMatAt p = tieM01 by simp [tieMatAt, byClass, hx, hy]]
    exact the_first_ways_word_acts_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show tieMatAt p = tieM10 by simp [tieMatAt, byClass, hx, hy]]
    exact the_first_ways_word_acts_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show tieMatAt p = tieM11 by simp [tieMatAt, byClass, hx, hy]]
    exact the_first_ways_word_acts_at_the_class_place_11 v

theorem at_every_place_the_tie_word_of_the_first_way_acts_by_its_matrix (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (tieWordAt p) (onlyAt p v) p) = tieMatAt p *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (tieWordAt (classOf p))
    (classOf p) a hx hy (tieMatAt p) (the_tie_word_at_a_places_class p) v
  rw [moveWord_tieWordAt _ _ hx, hp] at h
  exact h

theorem at_every_place_both_ways_words_of_the_tie_act_by_two_matrices (p : V3) (J : APFPaper6.TwoWays.Joint2) :
    toC (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks (tieWordAt p)
      (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) = (secondM (sixMat p) * firstM (tieMatAt p)) *ᵥ toC J := by
  rw [both_ways_words_from_both_ways_at_a_place,
    APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks sixTickList (onlyAt p v) p) (sixMat p)
      (fun v => at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p 2 v),
    APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks (tieWordAt p) (onlyAt p v) p) (tieMatAt p)
      (at_every_place_the_tie_word_of_the_first_way_acts_by_its_matrix p), Matrix.mulVec_mulVec]

theorem at_every_place_the_tie_repeat_on_the_opposite_corners (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    (p.x % 2 = 0 →
      toC (tieRepeatAt p J) (0, 1) = tieSign p * ((-12 - 4 * I) * toC J (0, 1) + (-12 + 4 * I) * toC J (1, 0)) ∧
      toC (tieRepeatAt p J) (1, 0) = tieSign p * ((12 - 4 * I) * toC J (1, 0))) ∧
    (p.x % 2 = 1 →
      toC (tieRepeatAt p J) (0, 1) = tieSign p * ((-12 + 4 * I) * toC J (0, 1)) ∧
      toC (tieRepeatAt p J) (1, 0) = tieSign p * ((12 - 4 * I) * toC J (0, 1) + (12 + 4 * I) * toC J (1, 0))) ∧
    toC (tieRepeatAt p J) (0, 0) = 0 ∧ toC (tieRepeatAt p J) (1, 1) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := APFOne.TieLoop.the_pair_making_on_opposite_sides_keeps_two_corners
    (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks (tieWordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p)
  have e1 : toC (tieRepeatAt p J) (0, 1) = ((secondM (sixMat p) * firstM (tieMatAt p)) *ᵥ toC J) (0, 1) := by
    rw [tieRepeatAt, k1, at_every_place_both_ways_words_of_the_tie_act_by_two_matrices]
  have e2 : toC (tieRepeatAt p J) (1, 0) = ((secondM (sixMat p) * firstM (tieMatAt p)) *ᵥ toC J) (1, 0) := by
    rw [tieRepeatAt, k2, at_every_place_both_ways_words_of_the_tie_act_by_two_matrices]
  refine ⟨fun hx => ?_, fun hx => ?_, k3, k4⟩ <;>
    rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [e1, e2, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11, sixMat, tieMatAt, byClass, tieSign, hx, hy,
      if_true, F00, F01, F10, F11, APFOne.TieLoop.tieFirstMat, tieM10, tieM01, tieM11] <;>
    norm_num <;> refine ⟨?_, ?_⟩ <;> ring_nf <;> simp [Complex.ext_iff] <;> ring_nf <;> trivial

theorem tieSign_normSq (p : V3) : Complex.normSq (tieSign p) = 1 := by
  unfold tieSign; split_ifs <;> simp

theorem repeats_at_a_place_of_even_first_coordinate (p : V3) (hx : p.x % 2 = 0) (j : ℕ) :
    toC ((tieRepeatAt p)^[j] (heldSixAt p)) (0, 1) = tieSign p ^ j * ((3 - I) * ((-12 - 4 * I) ^ j - (12 - 4 * I) ^ j)) ∧
      toC ((tieRepeatAt p)^[j] (heldSixAt p)) (1, 0) = tieSign p ^ j * (6 * (12 - 4 * I) ^ j) ∧
      toC ((tieRepeatAt p)^[j] (heldSixAt p)) (0, 0) = 0 ∧ toC ((tieRepeatAt p)^[j] (heldSixAt p)) (1, 1) = 0 := by
  induction j with
  | zero => simp [heldSixAt, hx, toC, cpart, Complex.ext_iff]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨he, -, h3, h4⟩ := at_every_place_the_tie_repeat_on_the_opposite_corners p _ i3 i4
    obtain ⟨h1, h2⟩ := he hx
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1, i1, i2]; ring
    · rw [h2, i2]; ring

theorem repeats_at_a_place_of_odd_first_coordinate (p : V3) (hx : p.x % 2 = 1) (j : ℕ) :
    toC ((tieRepeatAt p)^[j] (heldSixAt p)) (0, 1) = tieSign p ^ j * (6 * (-12 + 4 * I) ^ j) ∧
      toC ((tieRepeatAt p)^[j] (heldSixAt p)) (1, 0) = tieSign p ^ j * ((3 - I) * ((12 + 4 * I) ^ j - (-12 + 4 * I) ^ j)) ∧
      toC ((tieRepeatAt p)^[j] (heldSixAt p)) (0, 0) = 0 ∧ toC ((tieRepeatAt p)^[j] (heldSixAt p)) (1, 1) = 0 := by
  have hx' : ¬ p.x % 2 = 0 := by omega
  induction j with
  | zero => simp [heldSixAt, hx', toC, cpart, Complex.ext_iff]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨-, ho, h3, h4⟩ := at_every_place_the_tie_repeat_on_the_opposite_corners p _ i3 i4
    obtain ⟨h1, h2⟩ := ho hx
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1, i1]; ring
    · rw [h2, i1, i2]; ring

theorem the_record_weight_on_a_corner_at_a_place (p : V3) (c d : Fin 4) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (J : APFPaper6.TwoWays.Joint2) :
    jointWeightAt tubeFormLinks p c d J = Complex.normSq (toC J (ix (ctxSideAt p c), ix (ctxSideAt p d))) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [jointWeightAt, wordsAt, runFirst, runSecond, APFPaper6.TwoWaysGrid.onlyAtJ]

theorem the_two_turns_at_odd_places :
    Complex.normSq (-12 + 4 * I) = 160 ∧
      (12 + 4 * I : ℂ) = (starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I) := by
  refine ⟨by simp [Complex.normSq_apply]; norm_num, ?_⟩
  rw [APFSib.ThreeFourFive.z, map_mul, Complex.conj_I, map_div₀]
  simp only [map_add, map_mul, map_ofNat, Complex.conj_I]
  field_simp
  ring_nf
  have h3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  simp only [Complex.I_sq, h3]
  ring

theorem a_difference_of_powers_of_one_size (lam mu : ℂ) (hl : Complex.normSq lam = 160) (hm : Complex.normSq mu = 1)
    (j : ℕ) : Complex.normSq (lam ^ j - (mu * lam) ^ j) = 160 ^ j * (2 - 2 * (mu ^ j).re) := by
  rw [mul_pow, show lam ^ j - mu ^ j * lam ^ j = lam ^ j * (1 - mu ^ j) by ring, Complex.normSq_mul, map_pow, hl,
    APFOne.TieLoop.normSq_one_sub_of_unit _ (by rw [map_pow, hm, one_pow])]

theorem the_weights_after_j_repeats_at_every_place (p : V3) (j : ℕ) :
    (p.x % 2 = 0 →
      jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) = 10 * (160 ^ j * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j).re)) ∧
      jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) = 36 * 160 ^ j) ∧
    (p.x % 2 = 1 →
      jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) = 36 * 160 ^ j ∧
      jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) = 10 * (160 ^ j * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j).re))) := by
  have w01 := the_record_weight_on_a_corner_at_a_place p 0 1 (Or.inl rfl) (Or.inr rfl)
  have w10 := the_record_weight_on_a_corner_at_a_place p 1 0 (Or.inr rfl) (Or.inl rfl)
  simp only [ctxSideAt, ix, Matrix.cons_val_zero, Matrix.cons_val_one] at w01 w10
  have hs : ∀ n : ℕ, Complex.normSq (tieSign p ^ n) = 1 := fun n => by rw [map_pow, tieSign_normSq, one_pow]
  obtain ⟨-, -, e⟩ := APFOne.TieLoop.the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn
  obtain ⟨n0, -, -⟩ := APFOne.TieLoop.the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn
  obtain ⟨n1, e1⟩ := the_two_turns_at_odd_places
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨r1, r2, -, -⟩ := repeats_at_a_place_of_even_first_coordinate p hx j
    refine ⟨?_, ?_⟩
    · rw [w01, r1, Complex.normSq_mul, Complex.normSq_mul, hs, e, a_difference_of_powers_of_one_size _ _ n0
        APFOne.TieLoop.normSq_I_mul_z]
      simp [Complex.normSq_apply]; norm_num
    · rw [w10, r2, Complex.normSq_mul, Complex.normSq_mul, hs, map_pow,
        (APFOne.TieLoop.the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).2.1]
      simp []; norm_num
  · obtain ⟨r1, r2, -, -⟩ := repeats_at_a_place_of_odd_first_coordinate p hx j
    refine ⟨?_, ?_⟩
    · rw [w01, r1, Complex.normSq_mul, Complex.normSq_mul, hs, map_pow, n1]
      simp []; norm_num
    · have hc : Complex.normSq ((starRingEnd ℂ) (I * APFSib.ThreeFourFive.z)) = 1 := by
        rw [Complex.normSq_conj, APFOne.TieLoop.normSq_I_mul_z]
      rw [w10, r2, Complex.normSq_mul, Complex.normSq_mul, hs, e1,
        show ((starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I)) ^ j - (-12 + 4 * I) ^ j =
          -((-12 + 4 * I) ^ j - ((starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I)) ^ j) by ring,
        Complex.normSq_neg, a_difference_of_powers_of_one_size _ _ n1 hc, ← map_pow, Complex.conj_re]
      simp [Complex.normSq_apply]; norm_num

theorem the_ratio_of_the_two_record_weights_at_every_place (p : V3) (j : ℕ) :
    (p.x % 2 = 0 → jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) = 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re)) ∧
    (p.x % 2 = 1 → jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) = 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re)) := by
  obtain ⟨he, ho⟩ := the_weights_after_j_repeats_at_every_place p j
  have pj : (0 : ℝ) < 160 ^ j := by positivity
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [(he hx).1, (he hx).2]; field_simp; ring
  · rw [(ho hx).1, (ho hx).2]; field_simp; ring

theorem at_every_place_distinct_numbers_of_repeats_leave_the_two_record_weights_in_distinct_ratios (p : V3) (j j' : ℕ)
    (h : j ≠ j') :
    jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) * jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j'] (heldSixAt p)) ≠ jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j'] (heldSixAt p)) * jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) := by
  obtain ⟨he, ho⟩ := the_weights_after_j_repeats_at_every_place p j
  obtain ⟨he', ho'⟩ := the_weights_after_j_repeats_at_every_place p j'
  have p1 : (0 : ℝ) < 160 ^ j := by positivity
  have p2 : (0 : ℝ) < 160 ^ j' := by positivity
  intro hE
  apply APFOne.TieLoop.the_turns_of_two_counts_with_one_real_part j j' h
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx
  · rw [(he hx).1, (he hx).2, (he' hx).1, (he' hx).2] at hE
    have := mul_left_cancel₀ (by positivity : (360 : ℝ) * 160 ^ j * 160 ^ j' ≠ 0)
      (show (360 : ℝ) * 160 ^ j * 160 ^ j' * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j).re) =
        360 * 160 ^ j * 160 ^ j' * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j').re) by linarith)
    linarith
  · rw [(ho hx).1, (ho hx).2, (ho' hx).1, (ho' hx).2] at hE
    have := mul_left_cancel₀ (by positivity : (360 : ℝ) * 160 ^ j * 160 ^ j' ≠ 0)
      (show (360 : ℝ) * 160 ^ j * 160 ^ j' * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j').re) =
        360 * 160 ^ j * 160 ^ j' * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j).re) by linarith)
    linarith

theorem at_every_place_the_ratio_comes_near_every_value_from_nought_to_ten_ninths (p : V3) (t : ℝ) (h0 : 0 ≤ t)
    (h1 : t ≤ 10 / 9) (eps : ℝ) (he : 0 < eps) :
    ∃ j : ℕ, (p.x % 2 = 0 → |jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) - t| < eps) ∧
      (p.x % 2 = 1 → |jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) - t| < eps) := by
  obtain ⟨j, hj⟩ := APFOne.TieLoop.some_count_of_i_times_the_turn_has_its_real_part_near_any_value (1 - 9 / 5 * t)
    (by linarith) (by linarith) (9 / 5 * eps) (by linarith)
  have key : |5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re) - t| < eps := by
    have e : 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re) - t =
        -(5 / 9) * (((I * APFSib.ThreeFourFive.z) ^ j).re - (1 - 9 / 5 * t)) := by ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 9)]
    linarith
  obtain ⟨re, ro⟩ := the_ratio_of_the_two_record_weights_at_every_place p j
  exact ⟨j, fun hx => by rw [re hx]; exact key, fun hx => by rw [ro hx]; exact key⟩

/-- The theorem of the file: the tie's loop half at every place. -/
theorem at_every_place_through_the_tie_two_record_weights_tell_every_two_numbers_of_repeats_apart (p : V3) :
    (∀ J : APFPaper6.TwoWays.Joint2,
        APFPaper6.TwoWaysGrid.madePairF p false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks
          (tieWordAt p) (APFPaper6.TwoWaysGrid.onlyAtJ p p J))) =
          APFPaper6.TwoWaysGrid.onlyAtJ p p (tieRepeatAt p J)) ∧
      (∀ v : Num4, cpart (runThrough tubeFormLinks (tieWordAt p) (onlyAt p v) p) = tieMatAt p *ᵥ cpart v) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
        (p.x % 2 = 0 →
          toC (tieRepeatAt p J) (0, 1) = tieSign p * ((-12 - 4 * I) * toC J (0, 1) + (-12 + 4 * I) * toC J (1, 0)) ∧
          toC (tieRepeatAt p J) (1, 0) = tieSign p * ((12 - 4 * I) * toC J (1, 0))) ∧
        (p.x % 2 = 1 →
          toC (tieRepeatAt p J) (0, 1) = tieSign p * ((-12 + 4 * I) * toC J (0, 1)) ∧
          toC (tieRepeatAt p J) (1, 0) = tieSign p * ((12 - 4 * I) * toC J (0, 1) + (12 + 4 * I) * toC J (1, 0))) ∧
        toC (tieRepeatAt p J) (0, 0) = 0 ∧ toC (tieRepeatAt p J) (1, 1) = 0) ∧
      (Complex.normSq (tieSign p) = 1 ∧ Complex.normSq (-12 - 4 * I) = 160 ∧ Complex.normSq (12 - 4 * I) = 160 ∧
        (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I) ∧ Complex.normSq (-12 + 4 * I) = 160 ∧
        (12 + 4 * I : ℂ) = (starRingEnd ℂ) (I * APFSib.ThreeFourFive.z) * (-12 + 4 * I)) ∧
      (∀ j : ℕ,
        (p.x % 2 = 0 → jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) = 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re)) ∧
        (p.x % 2 = 1 → jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) = 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re))) ∧
      (∀ j j' : ℕ, j ≠ j' → jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) * jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j'] (heldSixAt p)) ≠ jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j'] (heldSixAt p)) * jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p))) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 10 / 9 → ∀ eps : ℝ, 0 < eps → ∃ j : ℕ,
        (p.x % 2 = 0 → |jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) - t| < eps) ∧
        (p.x % 2 = 1 → |jointWeightAt tubeFormLinks p 1 0 ((tieRepeatAt p)^[j] (heldSixAt p)) / jointWeightAt tubeFormLinks p 0 1 ((tieRepeatAt p)^[j] (heldSixAt p)) - t| < eps)) :=
  ⟨fun _ => rfl, at_every_place_the_tie_word_of_the_first_way_acts_by_its_matrix p,
    fun J h00 h11 => at_every_place_the_tie_repeat_on_the_opposite_corners p J h00 h11,
    ⟨tieSign_normSq p, (APFOne.TieLoop.the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).1,
      (APFOne.TieLoop.the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).2.1,
      (APFOne.TieLoop.the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).2.2,
      the_two_turns_at_odd_places.1, the_two_turns_at_odd_places.2⟩,
    the_ratio_of_the_two_record_weights_at_every_place p,
    at_every_place_distinct_numbers_of_repeats_leave_the_two_record_weights_in_distinct_ratios p,
    at_every_place_the_ratio_comes_near_every_value_from_nought_to_ten_ninths p⟩

end APFOne.TieEvery
