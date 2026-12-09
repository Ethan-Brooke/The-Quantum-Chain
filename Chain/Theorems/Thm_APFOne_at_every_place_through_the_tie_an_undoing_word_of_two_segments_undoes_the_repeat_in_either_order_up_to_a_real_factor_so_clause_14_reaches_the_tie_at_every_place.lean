/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_every_place_through_the_tie_an_undoing_word_of_two_segments_undoes_the_repeat_in_either_order_up_to_a_real_factor_so_clause_14_reaches_the_tie_at_every_place
title: At every place, through the tie, under the tube form: an undoing word of two segments undoes row 68's repeat up to a real factor, run after it or before it, on every joint held on the opposite corners; the factor is minus 10240, 5120 or minus 5120 by the place's class
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific: "Lets pivot to buttoning these up - can you
 formalize this plan with the sib and get to work?" Amendment D (18:58), item D2b. This seat's search and generator of
 this pass (the reads below, computed outside Lean and checked here). Pass 260 (the undoing word at the origin),
 row 68 (the tie at every place), pass 251 (a word moved by an even step acts at the moved place by the same matrix;
 six ticks at every place), used as they stand.
status: Theorems about the SUPPLIED world of record under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. The reads: what three, six, nine and twelve ticks of the first way carry from one place to another under the
    tube form, at the places the words of the classes (1, 0, 0), (0, 1, 0) and (1, 1, 0) pass through.
 2. At each class place each word acts by its matrix; a word moved by a step with both first coordinates even is the
    word at the moved place; so at every place each word acts by its class's matrix.
 3. At every place a segment on a joint held on the opposite corners leaves the opposite corners only, by a map read
    off the first way's matrix and the place's six ticks; row 68's repeat at a place is such a segment.
 4. At every place, on every joint held on the opposite corners, the undoing word after the tie's repeat, and the
    tie's repeat after the undoing word, each leave the place's factor times the joint.
 5. The factor is minus 10240, 5120 or minus 5120.
 6. The theorem of the file joins 2, 4 and 5.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. The undoing is up to a real factor, not
 exact: whether reversal up to a factor is clause 14's reversal-as-inverse is the author's reading (Amendment D,
 section 5, item 3). Nothing here says a weight, a state, a share or a ratio is a probability. Nothing here is a
 gauge group or a field.
-/
import Theorems.Thm_APFOne_through_the_tie_at_the_origin_an_undoing_word_of_two_segments_undoes_the_repeat_up_to_minus_10240_in_either_order_so_clause_14_reaches_the_tie_there
import Theorems.Thm_APFOne_at_every_place_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_z_so_two_record_weights_tell_every_two_numbers_of_repeats_apart
import Definitions.Def_APFOne_TheTiesUndoingWordAtEveryPlaceUnderTheTubeFormTwoFirstWaysWordsByClassTheSegmentAtAPlaceAndTheirMatricesAndFactor

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TieUndoEvery

theorem six_from_1_0_0_at_1_m4_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -4, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_m4_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -4, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -2, 2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_m2_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -2, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_0_0_at_2_m3_3_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v)
      ⟨2, -3, 3⟩) = ⟨-v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_m4_2, six_from_1_0_0_at_1_m4_4, six_from_1_0_0_at_1_m2_2, six_from_1_0_0_at_1_m2_4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_2_m3_3_at_1_m4_4_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨2, -3, 3⟩ v)
      ⟨1, -4, 4⟩) = ⟨0, 0, v.r + v.z, v.x - v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, 0, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m4_4_at_0_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨0, -1, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_m1_m2_m2, six_from_1_m4_4_at_m1_m2_0, six_from_1_m4_4_at_m1_0_m2, six_from_1_m4_4_at_m1_0_0, six_from_1_m4_4_at_1_m2_m2, six_from_1_m4_4_at_1_m2_0, six_from_1_m4_4_at_1_0_m2, six_from_1_m4_4_at_1_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, -2, 2⟩ = ⟨0, 0, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, -2, 2⟩ = ⟨-v.r + v.z, -v.x - v.y, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m4_4_at_1_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m4_4_at_0_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨0, -1, 1⟩ =
      ⟨-v.r + v.z, -v.x - v.y, -2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_m1_m2_0, six_from_1_m4_4_at_m1_m2_2, six_from_1_m4_4_at_m1_0_0, six_from_1_m4_4_at_m1_0_2, six_from_1_m4_4_at_1_m2_0, six_from_1_m4_4_at_1_m2_2, six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_1_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m4_4_at_m1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m4_4_at_0_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨0, 1, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_m1_0_m2, six_from_1_m4_4_at_m1_0_0, six_from_1_m4_4_at_m1_2_m2, six_from_1_m4_4_at_m1_2_0, six_from_1_m4_4_at_1_0_m2, six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_1_2_m2, six_from_1_m4_4_at_1_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_m1_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨-1, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_1_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨1, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m4_4_at_0_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨0, 1, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_m1_0_0, six_from_1_m4_4_at_m1_0_2, six_from_1_m4_4_at_m1_2_0, six_from_1_m4_4_at_m1_2_2, six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_1_0_2, six_from_1_m4_4_at_1_2_0, six_from_1_m4_4_at_1_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_3_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m4_4_at_3_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m4_4_at_3_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, 0, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m4_4_at_3_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m4_4_at_2_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨2, -1, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_1_m2_m2, six_from_1_m4_4_at_1_m2_0, six_from_1_m4_4_at_1_0_m2, six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_3_m2_m2, six_from_1_m4_4_at_3_m2_0, six_from_1_m4_4_at_3_0_m2, six_from_1_m4_4_at_3_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_3_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, -2, 2⟩ = ⟨v.x + v.y, -v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m4_4_at_3_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m4_4_at_2_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨2, -1, 1⟩ =
      ⟨2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y, v.r - v.z, v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_1_m2_0, six_from_1_m4_4_at_1_m2_2, six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_1_0_2, six_from_1_m4_4_at_3_m2_0, six_from_1_m4_4_at_3_m2_2, six_from_1_m4_4_at_3_0_0, six_from_1_m4_4_at_3_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m4_4_at_3_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m4_4_at_3_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m4_4_at_2_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨2, 1, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_1_0_m2, six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_1_2_m2, six_from_1_m4_4_at_1_2_0, six_from_1_m4_4_at_3_0_m2, six_from_1_m4_4_at_3_0_0, six_from_1_m4_4_at_3_2_m2, six_from_1_m4_4_at_3_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m4_4_at_3_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -4, 4⟩ v) ⟨3, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m4_4_at_2_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v) ⟨2, 1, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m4_4_at_1_0_0, six_from_1_m4_4_at_1_0_2, six_from_1_m4_4_at_1_2_0, six_from_1_m4_4_at_1_2_2, six_from_1_m4_4_at_3_0_0, six_from_1_m4_4_at_3_0_2, six_from_1_m4_4_at_3_2_0, six_from_1_m4_4_at_3_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem twelve_from_1_m4_4_at_1_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -4, 4⟩ v))
      ⟨1, 0, 0⟩ =
      ⟨2 * v.r + v.x + v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y + v.z, v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r + v.x + v.y + 2 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_m4_4_at_0_m1_m1, nine_from_1_m4_4_at_0_m1_1, nine_from_1_m4_4_at_0_1_m1, nine_from_1_m4_4_at_0_1_1, nine_from_1_m4_4_at_2_m1_m1, nine_from_1_m4_4_at_2_m1_1, nine_from_1_m4_4_at_2_1_m1, nine_from_1_m4_4_at_2_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩ = ⟨2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z, -2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 2⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, -2, 0⟩ = ⟨2 * v.r + 2 * v.z, 2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, -2, 2⟩ = ⟨-v.x + v.y, v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 0, 2⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_0_0_at_2_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, -1, 1⟩ =
      ⟨4 * v.r - 2 * v.x - 4 * v.y + 6 * v.z, 2 * v.r + 4 * v.x - 6 * v.y - 4 * v.z, -3 * v.r + 2 * v.x - 3 * v.z, -2 * v.r - 3 * v.x + 3 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_m2_0, six_from_1_0_0_at_1_m2_2, six_from_1_0_0_at_1_0_0, six_from_1_0_0_at_1_0_2, six_from_1_0_0_at_3_m2_0, six_from_1_0_0_at_3_m2_2, six_from_1_0_0_at_3_0_0, six_from_1_0_0_at_3_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_0_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_m2_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, -2, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_0_0_at_3_0_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 0, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_0_0_at_2_m1_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, -1, 3⟩ =
      ⟨-2 * v.r - 2 * v.y, -2 * v.x - 2 * v.z, -2 * v.r + v.x - v.y, -v.r - 2 * v.x - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_m2_2, six_from_1_0_0_at_1_m2_4, six_from_1_0_0_at_1_0_2, six_from_1_0_0_at_1_0_4, six_from_1_0_0_at_3_m2_2, six_from_1_0_0_at_3_m2_4, six_from_1_0_0_at_3_0_2, six_from_1_0_0_at_3_0_4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 2, 2⟩ = ⟨-v.r + v.z, -v.x - v.y, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 2, 0⟩ = ⟨-2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 2, 2⟩ = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_0_0_at_2_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, 1, 1⟩ =
      ⟨5 * v.r - v.x - v.y - v.z, v.r + 5 * v.x + v.y - v.z, -2 * v.r + 3 * v.x + 3 * v.y, -3 * v.r - 2 * v.x + 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_0_0, six_from_1_0_0_at_1_0_2, six_from_1_0_0_at_1_2_0, six_from_1_0_0_at_1_2_2, six_from_1_0_0_at_3_0_0, six_from_1_0_0_at_3_0_2, six_from_1_0_0_at_3_2_0, six_from_1_0_0_at_3_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_2_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 2, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_2_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 2, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_0_0_at_2_1_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, 1, 3⟩ =
      ⟨-v.r + 3 * v.x - v.y + v.z, -3 * v.r - v.x - v.y - v.z, -v.r + 2 * v.x + v.z, -2 * v.r - v.x - v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_0_2, six_from_1_0_0_at_1_0_4, six_from_1_0_0_at_1_2_2, six_from_1_0_0_at_1_2_4, six_from_1_0_0_at_3_0_2, six_from_1_0_0_at_3_0_4, six_from_1_0_0_at_3_2_2, six_from_1_0_0_at_3_2_4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_0_0_at_1_0_2_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v))
      ⟨1, 0, 2⟩) =
      ⟨0, 0, 8 * v.r - 8 * v.y + 8 * v.z, 8 * v.x - 8 * v.y - 8 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_0_0_at_2_m1_1, nine_from_1_0_0_at_2_m1_3, nine_from_1_0_0_at_2_1_1, nine_from_1_0_0_at_2_1_3]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_1_0_2_at_2_1_3_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨1, 0, 2⟩ v)
      ⟨2, 1, 3⟩) = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem six_from_2_1_3_at_0_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨0, -1, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_1_3_at_0_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨0, -1, 1⟩ = ⟨0, 0, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_1_3_at_0_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨0, 1, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_1_3_at_0_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨0, 1, 1⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_1_3_at_2_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨2, -1, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_1_3_at_2_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨2, -1, 1⟩ = ⟨v.r + v.z, v.x - v.y, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_2_1_3_at_2_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨2, 1, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_1_3_at_2_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 1, 3⟩ v) ⟨2, 1, 1⟩ = ⟨2 * v.z, -2 * v.y, v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_1_3_at_1_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 1, 3⟩ v) ⟨1, 0, 0⟩ =
      ⟨v.r + 2 * v.y + v.z, v.x - v.y + 2 * v.z, v.r + v.x + 3 * v.y + v.z, -v.r + v.x - v.y + 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_1_3_at_0_m1_m1, six_from_2_1_3_at_0_m1_1, six_from_2_1_3_at_0_1_m1, six_from_2_1_3_at_0_1_1, six_from_2_1_3_at_2_m1_m1, six_from_2_1_3_at_2_m1_1, six_from_2_1_3_at_2_1_m1, six_from_2_1_3_at_2_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_0_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 3, 2⟩ = ⟨-v.x - v.y, v.r - v.z, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_0_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_5_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 5, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_5_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 5, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_1_0_at_m1_4_3_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v)
      ⟨-1, 4, 3⟩) = ⟨0, 0, -v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_0_3_2, six_from_0_1_0_at_0_3_4, six_from_0_1_0_at_0_5_2, six_from_0_1_0_at_0_5_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_m1_4_3_at_0_5_4_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨-1, 4, 3⟩ v)
      ⟨0, 5, 4⟩) = ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem six_from_0_5_4_at_m2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_m1_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨-1, 0, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_m2_m1_m2, six_from_0_5_4_at_m2_m1_0, six_from_0_5_4_at_m2_1_m2, six_from_0_5_4_at_m2_1_0, six_from_0_5_4_at_0_m1_m2, six_from_0_5_4_at_0_m1_0, six_from_0_5_4_at_0_1_m2, six_from_0_5_4_at_0_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_m1_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨-1, 0, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_m2_m1_0, six_from_0_5_4_at_m2_m1_2, six_from_0_5_4_at_m2_1_0, six_from_0_5_4_at_m2_1_2, six_from_0_5_4_at_0_m1_0, six_from_0_5_4_at_0_m1_2, six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_0_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_0_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_m1_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨-1, 2, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_m2_1_m2, six_from_0_5_4_at_m2_1_0, six_from_0_5_4_at_m2_3_m2, six_from_0_5_4_at_m2_3_0, six_from_0_5_4_at_0_1_m2, six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_0_3_m2, six_from_0_5_4_at_0_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_m2_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨-2, 3, 2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_5_4_at_0_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨0, 3, 2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_5_4_at_m1_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨-1, 2, 1⟩ =
      ⟨v.x - v.y, -v.r - v.z, 2 * v.x - 2 * v.y, -2 * v.r - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_m2_1_0, six_from_0_5_4_at_m2_1_2, six_from_0_5_4_at_m2_3_0, six_from_0_5_4_at_m2_3_2, six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_0_1_2, six_from_0_5_4_at_0_3_0, six_from_0_5_4_at_0_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_5_4_at_2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_1_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨1, 0, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_0_m1_m2, six_from_0_5_4_at_0_m1_0, six_from_0_5_4_at_0_1_m2, six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_2_m1_m2, six_from_0_5_4_at_2_m1_0, six_from_0_5_4_at_2_1_m2, six_from_0_5_4_at_2_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_1_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨1, 0, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_0_m1_0, six_from_0_5_4_at_0_m1_2, six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_0_1_2, six_from_0_5_4_at_2_m1_0, six_from_0_5_4_at_2_m1_2, six_from_0_5_4_at_2_1_0, six_from_0_5_4_at_2_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_1_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨1, 2, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_0_1_m2, six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_0_3_m2, six_from_0_5_4_at_0_3_0, six_from_0_5_4_at_2_1_m2, six_from_0_5_4_at_2_1_0, six_from_0_5_4_at_2_3_m2, six_from_0_5_4_at_2_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_5_4_at_2_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 5, 4⟩ v) ⟨2, 3, 2⟩ = ⟨v.r + v.z, v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_5_4_at_1_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v) ⟨1, 2, 1⟩ =
      ⟨-2 * v.x + 2 * v.y, 2 * v.r + 2 * v.z, -v.x + v.y, v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_5_4_at_0_1_0, six_from_0_5_4_at_0_1_2, six_from_0_5_4_at_0_3_0, six_from_0_5_4_at_0_3_2, six_from_0_5_4_at_2_1_0, six_from_0_5_4_at_2_1_2, six_from_0_5_4_at_2_3_0, six_from_0_5_4_at_2_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_0_5_4_at_0_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 5, 4⟩ v))
      ⟨0, 1, 0⟩ =
      ⟨-2 * v.r + v.x - v.y - 2 * v.z, -v.r - 2 * v.x + 2 * v.y - v.z, -v.r + 2 * v.x - 2 * v.y - v.z, -2 * v.r - v.x + v.y - 2 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_5_4_at_m1_0_m1, nine_from_0_5_4_at_m1_0_1, nine_from_0_5_4_at_m1_2_m1, nine_from_0_5_4_at_m1_2_1, nine_from_0_5_4_at_1_0_m1, nine_from_0_5_4_at_1_0_1, nine_from_0_5_4_at_1_2_m1, nine_from_0_5_4_at_1_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -1, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -1, 2⟩ = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_1_0_at_m2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_1_0_at_m2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_0_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -1, 2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_0_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩ = ⟨4 * v.x, -4 * v.r, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_0_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 2⟩ = ⟨-2 * v.z, 2 * v.y, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_1_0_at_m1_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, 0, 1⟩ =
      ⟨3 * v.x - 3 * v.y - 2 * v.z, -3 * v.r + 2 * v.y - 3 * v.z, v.r - v.x + v.y + 5 * v.z, v.r + v.x - 5 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_m2_m1_0, six_from_0_1_0_at_m2_m1_2, six_from_0_1_0_at_m2_1_0, six_from_0_1_0_at_m2_1_2, six_from_0_1_0_at_0_m1_0, six_from_0_1_0_at_0_m1_2, six_from_0_1_0_at_0_1_0, six_from_0_1_0_at_0_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_m2_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_1_0_at_m1_0_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, 0, 3⟩ =
      ⟨-v.r - 2 * v.y - v.z, -v.x + v.y - 2 * v.z, -v.r - v.x - 3 * v.y - v.z, v.r - v.x + v.y - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_m2_m1_2, six_from_0_1_0_at_m2_m1_4, six_from_0_1_0_at_m2_1_2, six_from_0_1_0_at_m2_1_4, six_from_0_1_0_at_0_m1_2, six_from_0_1_0_at_0_m1_4, six_from_0_1_0_at_0_1_2, six_from_0_1_0_at_0_1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 3, 0⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 3, 2⟩ = ⟨0, 0, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_1_0_at_0_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_1_0_at_m1_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, 2, 1⟩ =
      ⟨-3 * v.x - 3 * v.y + 2 * v.z, 3 * v.r - 2 * v.y - 3 * v.z, -4 * v.r + 6 * v.x + 4 * v.y - 2 * v.z, -6 * v.r - 4 * v.x + 2 * v.y + 4 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_m2_1_0, six_from_0_1_0_at_m2_1_2, six_from_0_1_0_at_m2_3_0, six_from_0_1_0_at_m2_3_2, six_from_0_1_0_at_0_1_0, six_from_0_1_0_at_0_1_2, six_from_0_1_0_at_0_3_0, six_from_0_1_0_at_0_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_1_0_at_m1_2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, 2, 3⟩ =
      ⟨-v.r - 2 * v.y + v.z, -v.x - v.y - 2 * v.z, -2 * v.r - 2 * v.y, -2 * v.x - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_m2_1_2, six_from_0_1_0_at_m2_1_4, six_from_0_1_0_at_m2_3_2, six_from_0_1_0_at_m2_3_4, six_from_0_1_0_at_0_1_2, six_from_0_1_0_at_0_1_4, six_from_0_1_0_at_0_3_2, six_from_0_1_0_at_0_3_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_0_1_0_at_0_1_2_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v))
      ⟨0, 1, 2⟩) =
      ⟨-8 * v.r + 8 * v.x + 8 * v.y, -8 * v.r - 8 * v.x + 8 * v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_1_0_at_m1_0_1, nine_from_0_1_0_at_m1_0_3, nine_from_0_1_0_at_m1_2_1, nine_from_0_1_0_at_m1_2_3]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_0_1_2_at_m1_0_3_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 1, 2⟩ v)
      ⟨-1, 0, 3⟩) = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem six_from_m1_0_3_at_m1_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨-1, 0, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_0_3_at_m1_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨-1, 0, 1⟩ = ⟨v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_0_3_at_m1_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨-1, 2, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_0_3_at_m1_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨-1, 2, 1⟩ = ⟨-v.x - v.y, v.r - v.z, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_m1_0_3_at_1_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨1, 0, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_0_3_at_1_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨1, 0, 1⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_0_3_at_1_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨1, 2, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_0_3_at_1_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, 0, 3⟩ v) ⟨1, 2, 1⟩ = ⟨-v.r + v.z, -v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_m1_0_3_at_0_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, 0, 3⟩ v) ⟨0, 1, 0⟩ =
      ⟨v.r - 3 * v.x + v.y - v.z, 3 * v.r + v.x + v.y + v.z, v.r - 2 * v.x - v.z, 2 * v.r + v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_0_3_at_m1_0_m1, six_from_m1_0_3_at_m1_0_1, six_from_m1_0_3_at_m1_2_m1, six_from_m1_0_3_at_m1_2_1, six_from_m1_0_3_at_1_0_m1, six_from_m1_0_3_at_1_0_1, six_from_m1_0_3_at_1_2_m1, six_from_m1_0_3_at_1_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -1, 2⟩ = ⟨v.r + v.z, v.x - v.y, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m1_2_at_1_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 2⟩ v) ⟨1, -1, 4⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_m1_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_m1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_m1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_m1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_4_at_0_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨0, 0, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_m1_m1_m2, six_from_1_m1_4_at_m1_m1_0, six_from_1_m1_4_at_m1_1_m2, six_from_1_m1_4_at_m1_1_0, six_from_1_m1_4_at_1_m1_m2, six_from_1_m1_4_at_1_m1_0, six_from_1_m1_4_at_1_1_m2, six_from_1_m1_4_at_1_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_m1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, -1, 2⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_m1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, 1, 2⟩ = ⟨0, 0, v.x + v.y, -v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m1_4_at_1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, -1, 2⟩ = ⟨-v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, 1, 2⟩ = ⟨-v.x - v.y, v.r - v.z, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_m1_4_at_0_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨0, 0, 1⟩ =
      ⟨-2 * v.r + v.x - v.y + 2 * v.z, -v.r - 2 * v.x - 2 * v.y - v.z, -2 * v.r - 2 * v.y, -2 * v.x - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_m1_m1_0, six_from_1_m1_4_at_m1_m1_2, six_from_1_m1_4_at_m1_1_0, six_from_1_m1_4_at_m1_1_2, six_from_1_m1_4_at_1_m1_0, six_from_1_m1_4_at_1_m1_2, six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_1_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_m1_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_m1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_4_at_0_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨0, 2, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_m1_1_m2, six_from_1_m1_4_at_m1_1_0, six_from_1_m1_4_at_m1_3_m2, six_from_1_m1_4_at_m1_3_0, six_from_1_m1_4_at_1_1_m2, six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_1_3_m2, six_from_1_m1_4_at_1_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_m1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨-1, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨1, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_4_at_0_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨0, 2, 1⟩ =
      ⟨-v.x - v.y, v.r - v.z, v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_m1_1_0, six_from_1_m1_4_at_m1_1_2, six_from_1_m1_4_at_m1_3_0, six_from_1_m1_4_at_m1_3_2, six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_1_1_2, six_from_1_m1_4_at_1_3_0, six_from_1_m1_4_at_1_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_3_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m1_4_at_3_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m1_4_at_3_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m1_4_at_3_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m1_4_at_2_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨2, 0, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_1_m1_m2, six_from_1_m1_4_at_1_m1_0, six_from_1_m1_4_at_1_1_m2, six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_3_m1_m2, six_from_1_m1_4_at_3_m1_0, six_from_1_m1_4_at_3_1_m2, six_from_1_m1_4_at_3_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_3_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, -1, 2⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_3_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, 1, 2⟩ = ⟨v.x + v.y, -v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_m1_4_at_2_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨2, 0, 1⟩ =
      ⟨2 * v.r + 2 * v.y, 2 * v.x + 2 * v.z, 2 * v.r + v.x + v.y, -v.r + 2 * v.x + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_1_m1_0, six_from_1_m1_4_at_1_m1_2, six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_1_1_2, six_from_1_m1_4_at_3_m1_0, six_from_1_m1_4_at_3_m1_2, six_from_1_m1_4_at_3_1_0, six_from_1_m1_4_at_3_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_4_at_3_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_m1_4_at_3_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m1_4_at_2_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨2, 2, -1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_1_1_m2, six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_1_3_m2, six_from_1_m1_4_at_1_3_0, six_from_1_m1_4_at_3_1_m2, six_from_1_m1_4_at_3_1_0, six_from_1_m1_4_at_3_3_m2, six_from_1_m1_4_at_3_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_4_at_3_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 4⟩ v) ⟨3, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_1_m1_4_at_2_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v) ⟨2, 2, 1⟩ =
      ⟨-v.r + v.x + v.y + v.z, -v.r - v.x - v.y + v.z, -v.r + v.z, -v.x - v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_4_at_1_1_0, six_from_1_m1_4_at_1_1_2, six_from_1_m1_4_at_1_3_0, six_from_1_m1_4_at_1_3_2, six_from_1_m1_4_at_3_1_0, six_from_1_m1_4_at_3_1_2, six_from_1_m1_4_at_3_3_0, six_from_1_m1_4_at_3_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_m1_4_at_1_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 4⟩ v))
      ⟨1, 1, 0⟩ =
      ⟨4 * v.r + 2 * v.x + 4 * v.y, -2 * v.r + 4 * v.x + 4 * v.z, 4 * v.r - 2 * v.x + 2 * v.y - 2 * v.z, 2 * v.r + 4 * v.x + 2 * v.y + 2 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_m1_4_at_0_0_m1, nine_from_1_m1_4_at_0_0_1, nine_from_1_m1_4_at_0_2_m1, nine_from_1_m1_4_at_0_2_1, nine_from_1_m1_4_at_2_0_m1, nine_from_1_m1_4_at_2_0_1, nine_from_1_m1_4_at_2_2_m1, nine_from_1_m1_4_at_2_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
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

theorem six_from_1_1_0_at_m1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 2⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, 0⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, 2⟩ = ⟨0, 0, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_1_1_0_at_1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩ = ⟨-2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 2⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 3, 2⟩ = ⟨-v.x - v.y, v.r - v.z, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_1_0_at_0_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨0, 2, 1⟩ =
      ⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r + 6 * v.y, -2 * v.x + 6 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_m1_1_0, six_from_1_1_0_at_m1_1_2, six_from_1_1_0_at_m1_3_0, six_from_1_1_0_at_m1_3_2, six_from_1_1_0_at_1_1_0, six_from_1_1_0_at_1_1_2, six_from_1_1_0_at_1_3_0, six_from_1_1_0_at_1_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_m1_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_1_0_at_0_2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨0, 2, 3⟩ =
      ⟨-v.r - 2 * v.x - 2 * v.y - v.z, 2 * v.r - v.x + v.y - 2 * v.z, -2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_m1_1_2, six_from_1_1_0_at_m1_1_4, six_from_1_1_0_at_m1_3_2, six_from_1_1_0_at_m1_3_4, six_from_1_1_0_at_1_1_2, six_from_1_1_0_at_1_1_4, six_from_1_1_0_at_1_3_2, six_from_1_1_0_at_1_3_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_5_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 5, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_m1_5_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 5, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_5_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 5, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_5_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 5, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_1_0_at_0_4_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨0, 4, 1⟩ =
      ⟨-v.x - v.y, v.r - v.z, v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_m1_3_0, six_from_1_1_0_at_m1_3_2, six_from_1_1_0_at_m1_5_0, six_from_1_1_0_at_m1_5_2, six_from_1_1_0_at_1_3_0, six_from_1_1_0_at_1_3_2, six_from_1_1_0_at_1_5_0, six_from_1_1_0_at_1_5_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_5_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 5, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_5_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 5, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_1_0_at_0_4_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨0, 4, 3⟩ =
      ⟨-v.r + v.z, -v.x - v.y, -v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_m1_3_2, six_from_1_1_0_at_m1_3_4, six_from_1_1_0_at_m1_5_2, six_from_1_1_0_at_m1_5_4, six_from_1_1_0_at_1_3_2, six_from_1_1_0_at_1_3_4, six_from_1_1_0_at_1_5_2, six_from_1_1_0_at_1_5_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_1_0_at_1_3_2_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v))
      ⟨1, 3, 2⟩) =
      ⟨4 * v.x - 4 * v.y - 4 * v.z, -4 * v.r + 4 * v.y - 4 * v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_1_0_at_0_2_1, nine_from_1_1_0_at_0_2_3, nine_from_1_1_0_at_0_4_1, nine_from_1_1_0_at_0_4_3]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_1_3_2_at_2_4_3_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨1, 3, 2⟩ v)
      ⟨2, 4, 3⟩) = ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem six_from_2_4_3_at_0_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨0, 0, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_4_3_at_0_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨0, 0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_4_3_at_0_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨0, 2, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_4_3_at_0_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨0, 2, 1⟩ = ⟨0, 0, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_4_3_at_2_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨2, 0, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_4_3_at_2_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨2, 0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_4_3_at_2_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨2, 2, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_4_3_at_2_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 4, 3⟩ v) ⟨2, 2, 1⟩ = ⟨v.r + v.z, v.x - v.y, v.r + v.z, v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_4_3_at_1_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 4, 3⟩ v) ⟨1, 1, 0⟩ =
      ⟨-v.x + v.y, v.r + v.z, -v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_4_3_at_0_0_m1, six_from_2_4_3_at_0_0_1, six_from_2_4_3_at_0_2_m1, six_from_2_4_3_at_0_2_1, six_from_2_4_3_at_2_0_m1, six_from_2_4_3_at_2_0_1, six_from_2_4_3_at_2_2_m1, six_from_2_4_3_at_2_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem undoAAt_class_10 : undoAAt ⟨1, 0, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨2, -3, 3⟩ true] ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨1, -4, 4⟩ false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks := by
  simp [undoAAt, vadd]

theorem the_word_A_acts_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoAAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = undoA10 *ᵥ cpart v := by
  rw [undoAAt_class_10]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_0_0_at_2_m3_3_with, three_from_2_m3_3_at_1_m4_4_against, twelve_from_1_m4_4_at_1_0_0]
  ext i
  fin_cases i <;> simp [cpart, undoA10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoBAt_class_10 : undoBAt ⟨1, 0, 0⟩ = APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨1, 0, 2⟩ false] ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨2, 1, 3⟩ true] ++ APFSib.Holonomy.nineTicks := by
  simp [undoBAt, vadd]

theorem the_word_B_acts_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoBAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = undoB10 *ᵥ cpart v := by
  rw [undoBAt_class_10]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [twelve_from_1_0_0_at_1_0_2_against, three_from_1_0_2_at_2_1_3_with, nine_from_2_1_3_at_1_0_0]
  ext i
  fin_cases i <;> simp [cpart, undoB10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoAAt_class_01 : undoAAt ⟨0, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨-1, 4, 3⟩ false] ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨0, 5, 4⟩ true] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks := by
  simp [undoAAt, vadd]

theorem the_word_A_acts_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoAAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = undoA01 *ᵥ cpart v := by
  rw [undoAAt_class_01]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_0_1_0_at_m1_4_3_against, three_from_m1_4_3_at_0_5_4_with, twelve_from_0_5_4_at_0_1_0]
  ext i
  fin_cases i <;> simp [cpart, undoA01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoBAt_class_01 : undoBAt ⟨0, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨0, 1, 2⟩ true] ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨-1, 0, 3⟩ false] ++ APFSib.Holonomy.nineTicks := by
  simp [undoBAt, vadd]

theorem the_word_B_acts_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoBAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = undoB01 *ᵥ cpart v := by
  rw [undoBAt_class_01]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [twelve_from_0_1_0_at_0_1_2_with, three_from_0_1_2_at_m1_0_3_against, nine_from_m1_0_3_at_0_1_0]
  ext i
  fin_cases i <;> simp [cpart, undoB01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoAAt_class_11 : undoAAt ⟨1, 1, 0⟩ = sixTickList ++ [.make ⟨1, -1, 2⟩ true] ++ sixTickList ++
    [.make ⟨1, -1, 4⟩ true] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks := by
  simp [undoAAt, vadd]

theorem the_word_A_acts_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoAAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = undoA11 *ᵥ cpart v := by
  rw [undoAAt_class_11]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making,
    APFOne.TieLoop.runThrough_sixTickList]
  rw [six_from_1_1_0_at_1_m1_2, six_from_1_m1_2_at_1_m1_4, twelve_from_1_m1_4_at_1_1_0]
  ext i
  fin_cases i <;> simp [cpart, undoA11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff, APFPaper6.MarkWorld.partOn] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoBAt_class_11 : undoBAt ⟨1, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨1, 3, 2⟩ true] ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨2, 4, 3⟩ true] ++ APFSib.Holonomy.nineTicks := by
  simp [undoBAt, vadd]

theorem the_word_B_acts_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoBAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = undoB11 *ᵥ cpart v := by
  rw [undoBAt_class_11]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [twelve_from_1_1_0_at_1_3_2_with, three_from_1_3_2_at_2_4_3_with, nine_from_2_4_3_at_1_1_0]
  ext i
  fin_cases i <;> simp [cpart, undoB11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoAAt_class_00 : undoAAt ⟨0, 0, 0⟩ = APFOne.TieUndo.undoFirstA := by
  simp [undoAAt, vadd, APFOne.TieUndo.undoFirstA]

theorem undoBAt_class_00 : undoBAt ⟨0, 0, 0⟩ = APFOne.TieUndo.undoFirstB := by
  simp [undoBAt, vadd, APFOne.TieUndo.undoFirstB]

theorem moveWord_undoAAt (c a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    moveWord a (undoAAt c) = undoAAt (vadd c a) := by
  have hpx : (vadd c a).x % 2 = c.x % 2 := by simp only [vadd]; omega
  have hpy : (vadd c a).y % 2 = c.y % 2 := by simp only [vadd]; omega
  unfold undoAAt
  rw [hpx, hpy]
  have e : ∀ q : V3, vadd (vadd c q) a = vadd (vadd c a) q := fun q => by ext <;> simp only [vadd] <;> ring
  split_ifs <;> simp [moveWord, moveStep, APFSib.Holonomy.nineTicks, APFSib.Holonomy.threeTicks, sixTickList, e]

theorem moveWord_undoBAt (c a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    moveWord a (undoBAt c) = undoBAt (vadd c a) := by
  have hpx : (vadd c a).x % 2 = c.x % 2 := by simp only [vadd]; omega
  have hpy : (vadd c a).y % 2 = c.y % 2 := by simp only [vadd]; omega
  unfold undoBAt
  rw [hpx, hpy]
  have e : ∀ q : V3, vadd (vadd c q) a = vadd (vadd c a) q := fun q => by ext <;> simp only [vadd] <;> ring
  split_ifs <;> simp [moveWord, moveStep, APFSib.Holonomy.nineTicks, APFSib.Holonomy.threeTicks, sixTickList, e]

theorem the_word_A_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (undoAAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      undoMatAAt p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
      show undoMatAAt p = APFOne.TieUndo.undoMatA by simp [undoMatAAt, byClass, hx, hy], undoAAt_class_00]
    exact APFOne.TieUndo.undoA_acts_at_the_origin_by_its_matrix v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show undoMatAAt p = undoA01 by simp [undoMatAAt, byClass, hx, hy]]
    exact the_word_A_acts_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show undoMatAAt p = undoA10 by simp [undoMatAAt, byClass, hx, hy]]
    exact the_word_A_acts_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show undoMatAAt p = undoA11 by simp [undoMatAAt, byClass, hx, hy]]
    exact the_word_A_acts_at_the_class_place_11 v

theorem the_word_B_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (undoBAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      undoMatBAt p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
      show undoMatBAt p = APFOne.TieUndo.undoMatB by simp [undoMatBAt, byClass, hx, hy], undoBAt_class_00]
    exact APFOne.TieUndo.undoB_acts_at_the_origin_by_its_matrix v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show undoMatBAt p = undoB01 by simp [undoMatBAt, byClass, hx, hy]]
    exact the_word_B_acts_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show undoMatBAt p = undoB10 by simp [undoMatBAt, byClass, hx, hy]]
    exact the_word_B_acts_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show undoMatBAt p = undoB11 by simp [undoMatBAt, byClass, hx, hy]]
    exact the_word_B_acts_at_the_class_place_11 v

theorem at_every_place_the_word_A_acts_by_its_matrix (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (undoAAt p) (onlyAt p v) p) = undoMatAAt p *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (undoAAt (classOf p))
    (classOf p) a hx hy (undoMatAAt p) (the_word_A_at_a_places_class p) v
  rw [moveWord_undoAAt _ _ hx hy, hp] at h
  exact h

theorem at_every_place_the_word_B_acts_by_its_matrix (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (undoBAt p) (onlyAt p v) p) = undoMatBAt p *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (undoBAt (classOf p))
    (classOf p) a hx hy (undoMatBAt p) (the_word_B_at_a_places_class p) v
  rw [moveWord_undoBAt _ _ hx hy, hp] at h
  exact h

theorem a_segment_at_a_place_on_opposite_corners (p : V3) (l : List OneStep) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ v : Num4, cpart (runThrough tubeFormLinks l (onlyAt p v) p) = M *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (tieSegmentAt p l J) (0, 1) = M 0 0 * sixMat p 1 1 * toC J (0, 1) + M 0 1 * sixMat p 1 0 * toC J (1, 0) ∧
      toC (tieSegmentAt p l J) (1, 0) = M 1 0 * sixMat p 0 1 * toC J (0, 1) + M 1 1 * sixMat p 0 0 * toC J (1, 0) ∧
      toC (tieSegmentAt p l J) (0, 0) = 0 ∧ toC (tieSegmentAt p l J) (1, 1) = 0 := by
  have hJ : toC (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks l
      (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) = (secondM (sixMat p) * firstM M) *ᵥ toC J := by
    rw [both_ways_words_from_both_ways_at_a_place,
      APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks sixTickList (onlyAt p v) p) (sixMat p)
        (fun v => at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p 2 v),
      APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks l (onlyAt p v) p) M hM, Matrix.mulVec_mulVec]
  obtain ⟨h1, h2, h3, h4⟩ := APFOne.TieLoop.the_pair_making_on_opposite_sides_keeps_two_corners
    (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks l (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p)
  refine ⟨?_, ?_, h3, h4⟩
  · rw [tieSegmentAt, h1, hJ, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]; ring
  · rw [tieSegmentAt, h2, hJ, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]; ring

theorem the_tie_repeat_at_a_place_is_a_segment (p : V3) (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TieEvery.tieRepeatAt p J = tieSegmentAt p (APFOne.TieEvery.tieWordAt p) J := rfl

theorem at_every_place_the_tie_repeat_on_opposite_corners_by_its_class_matrix (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (APFOne.TieEvery.tieRepeatAt p J) (0, 1) = APFOne.TieEvery.tieMatAt p 0 0 * sixMat p 1 1 * toC J (0, 1) +
        APFOne.TieEvery.tieMatAt p 0 1 * sixMat p 1 0 * toC J (1, 0) ∧
      toC (APFOne.TieEvery.tieRepeatAt p J) (1, 0) = APFOne.TieEvery.tieMatAt p 1 0 * sixMat p 0 1 * toC J (0, 1) +
        APFOne.TieEvery.tieMatAt p 1 1 * sixMat p 0 0 * toC J (1, 0) ∧
      toC (APFOne.TieEvery.tieRepeatAt p J) (0, 0) = 0 ∧ toC (APFOne.TieEvery.tieRepeatAt p J) (1, 1) = 0 := by
  rw [the_tie_repeat_at_a_place_is_a_segment]
  exact a_segment_at_a_place_on_opposite_corners p _ _
    (APFOne.TieEvery.at_every_place_the_tie_word_of_the_first_way_acts_by_its_matrix p) J h00 h11

theorem at_every_place_the_undoing_word_after_the_tie_repeat (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (0, 1) = undoFactorAt p * toC J (0, 1) ∧
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (1, 0) = undoFactorAt p * toC J (1, 0) ∧
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (0, 0) = 0 ∧
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (1, 1) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := at_every_place_the_tie_repeat_on_opposite_corners_by_its_class_matrix p J h00 h11
  obtain ⟨b1, b2, b3, b4⟩ := a_segment_at_a_place_on_opposite_corners p (undoBAt p) (undoMatBAt p)
    (at_every_place_the_word_B_acts_by_its_matrix p) (APFOne.TieEvery.tieRepeatAt p J) k3 k4
  obtain ⟨a1, a2, a3, a4⟩ := a_segment_at_a_place_on_opposite_corners p (undoAAt p) (undoMatAAt p)
    (at_every_place_the_word_A_acts_by_its_matrix p) (tieSegmentAt p (undoBAt p) (APFOne.TieEvery.tieRepeatAt p J)) b3 b4
  unfold tieUndoAt
  refine ⟨?_, ?_, a3, a4⟩ <;> simp only [a1, a2, b1, b2, k1, k2] <;>
    rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [undoMatAAt, undoMatBAt, undoFactorAt, sixMat, APFOne.TieEvery.tieMatAt, byClass, hx, hy] <;> norm_num <;>
    simp [F00, F01, F10, F11, undoA10, undoA01, undoA11, undoB10, undoB01, undoB11, APFOne.TieUndo.undoMatA,
      APFOne.TieUndo.undoMatB, APFOne.TieLoop.tieFirstMat, APFOne.TieEvery.tieM10, APFOne.TieEvery.tieM01,
      APFOne.TieEvery.tieM11] <;> apply Complex.ext <;> simp <;> ring

theorem at_every_place_the_tie_repeat_after_the_undoing_word (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (0, 1) = undoFactorAt p * toC J (0, 1) ∧
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (1, 0) = undoFactorAt p * toC J (1, 0) ∧
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (0, 0) = 0 ∧
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (1, 1) = 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := a_segment_at_a_place_on_opposite_corners p (undoBAt p) (undoMatBAt p)
    (at_every_place_the_word_B_acts_by_its_matrix p) J h00 h11
  obtain ⟨a1, a2, a3, a4⟩ := a_segment_at_a_place_on_opposite_corners p (undoAAt p) (undoMatAAt p)
    (at_every_place_the_word_A_acts_by_its_matrix p) (tieSegmentAt p (undoBAt p) J) b3 b4
  obtain ⟨k1, k2, k3, k4⟩ := at_every_place_the_tie_repeat_on_opposite_corners_by_its_class_matrix p (tieUndoAt p J) a3 a4
  refine ⟨?_, ?_, k3, k4⟩ <;> simp only [k1, k2] <;> unfold tieUndoAt <;> simp only [a1, a2, b1, b2] <;>
    rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [undoMatAAt, undoMatBAt, undoFactorAt, sixMat, APFOne.TieEvery.tieMatAt, byClass, hx, hy] <;> norm_num <;>
    simp [F00, F01, F10, F11, undoA10, undoA01, undoA11, undoB10, undoB01, undoB11, APFOne.TieUndo.undoMatA,
      APFOne.TieUndo.undoMatB, APFOne.TieLoop.tieFirstMat, APFOne.TieEvery.tieM10, APFOne.TieEvery.tieM01,
      APFOne.TieEvery.tieM11] <;> apply Complex.ext <;> simp <;> ring

theorem the_factor_is_real_and_not_nought (p : V3) :
    undoFactorAt p = -10240 ∨ undoFactorAt p = 5120 ∨ undoFactorAt p = -5120 := by
  unfold undoFactorAt byClass
  split_ifs <;> simp

theorem at_every_place_through_the_tie_an_undoing_word_undoes_the_repeat_up_to_a_real_factor :
    (∀ (p : V3) (v : Num4), cpart (runThrough tubeFormLinks (undoAAt p) (onlyAt p v) p) = undoMatAAt p *ᵥ cpart v) ∧
    (∀ (p : V3) (v : Num4), cpart (runThrough tubeFormLinks (undoBAt p) (onlyAt p v) p) = undoMatBAt p *ᵥ cpart v) ∧
    (∀ (p : V3) (J : APFPaper6.TwoWays.Joint2), toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (0, 1) = undoFactorAt p * toC J (0, 1) ∧
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (1, 0) = undoFactorAt p * toC J (1, 0) ∧
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (0, 0) = 0 ∧
      toC (tieUndoAt p (APFOne.TieEvery.tieRepeatAt p J)) (1, 1) = 0) ∧
    (∀ (p : V3) (J : APFPaper6.TwoWays.Joint2), toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (0, 1) = undoFactorAt p * toC J (0, 1) ∧
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (1, 0) = undoFactorAt p * toC J (1, 0) ∧
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (0, 0) = 0 ∧
      toC (APFOne.TieEvery.tieRepeatAt p (tieUndoAt p J)) (1, 1) = 0) ∧
    (∀ p : V3, undoFactorAt p = -10240 ∨ undoFactorAt p = 5120 ∨ undoFactorAt p = -5120) :=
  ⟨at_every_place_the_word_A_acts_by_its_matrix, at_every_place_the_word_B_acts_by_its_matrix,
    fun p J h00 h11 => at_every_place_the_undoing_word_after_the_tie_repeat p J h00 h11,
    fun p J h00 h11 => at_every_place_the_tie_repeat_after_the_undoing_word p J h00 h11,
    the_factor_is_real_and_not_nought⟩

end APFOne.TieUndoEvery
