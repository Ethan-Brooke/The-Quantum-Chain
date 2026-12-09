/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_through_the_tie_at_the_origin_an_undoing_word_of_two_segments_undoes_the_repeat_up_to_minus_10240_in_either_order_so_clause_14_reaches_the_tie_there
title: Through the tie at the origin, under the tube form: an undoing word of two segments, each a first-way word, six ticks of the second way and the tie's making on opposite sides, undoes the tie's repeat of pass 253 up to minus 10240, run after it or before it, on every joint held on the opposite corners
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 18:53 Pacific: "Lets pivot to buttoning these up - can you
 formalize this plan with the sib and get to work?" Amendment D to THE ONE PLAN (18:58), item D2. This seat's
 script of pass 254 (the undoing word, found by search and checked by the full joint simulation) and this pass's
 generator (the reads below, computed outside Lean and checked here). Pass 253's file (the tie's repeat, its
 matrix and the corner lemmas), used as it stands.
status: Theorems about the SUPPLIED world of record under the tube form, at the origin only. Nothing is derived
 from the inputs. Every other place is not typed here.
statement: in words.
 1. The reads: what three, six, nine and twelve ticks of the first way carry from one place to another under the
    tube form, at the places the two words pass through, each as four whole-number forms.
 2. The first way's two words act at the origin by undoMatA and undoMatB.
 3. Both ways' words of a segment act on the joint held at the origin by six ticks of the second way after the
    first way's matrix. On a joint held on the opposite corners a segment leaves the opposite corners only, by an
    upper triangular map read off the first way's matrix. The tie's repeat is the segment of pass 253's word.
 4. On every joint held on the opposite corners, the undoing word after the tie's repeat, and the tie's repeat
    after the undoing word, each leave minus 10240 times the joint.
 5. As maps of the opposite corners, the undoing word's (768 - 256i, 768 - 256i; 0, -768 - 256i) and the
    repeat's (-12 - 4i, -12 + 4i; 0, 12 - 4i) multiply to minus 10240 in either order.
 6. The theorem of the file joins 2 to 5.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. The undoing is up to a real factor,
 not exact: whether reversal up to a factor is clause 14's reversal-as-inverse is the author's reading (Amendment
 D, section 5, item 3). Nothing here says a weight, a state, a share or a ratio is a probability. Nothing here is
 a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesUndoingWordAtTheOriginUnderTheTubeFormTwoSegmentsEachAFirstWaysWordSixTicksOfTheSecondAndThePairMakingAndTheirMatrices
import Theorems.Thm_APFOne_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_times_the_three_four_five_turn_so_two_record_weights_tell_every_two_numbers_of_repeats_apart

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TieUndo

theorem three_from_0_0_0_at_m1_m1_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 0, 0⟩ v)
      ⟨-1, -1, -1⟩) = ⟨0, 0, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_m1_m1_m1_at_1_1_m5 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, -1⟩ v) ⟨1, 1, -5⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_m1_at_1_1_m3 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, -1⟩ v) ⟨1, 1, -3⟩ = ⟨-v.r + v.z, -v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_m1_at_1_3_m5 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, -1⟩ v) ⟨1, 3, -5⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_m1_at_1_3_m3 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, -1⟩ v) ⟨1, 3, -3⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_m1_at_0_2_m4 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, -1⟩ v)
      ⟨0, 2, -4⟩) = ⟨0, 0, -v.x - v.y, v.r - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_m1_at_1_1_m5, six_from_m1_m1_m1_at_1_1_m3, six_from_m1_m1_m1_at_1_3_m5, six_from_m1_m1_m1_at_1_3_m3]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem six_from_0_2_m4_at_m2_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_m2_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_m2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, 0, -2⟩ = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_2_m4_at_m2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, 0, -2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_m1_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨-1, -1, -1⟩ =
      ⟨-v.x + v.y, v.r + v.z, -v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_m2_m2_m2, six_from_0_2_m4_at_m2_m2_0, six_from_0_2_m4_at_m2_0_m2, six_from_0_2_m4_at_m2_0_0, six_from_0_2_m4_at_0_m2_m2, six_from_0_2_m4_at_0_m2_0, six_from_0_2_m4_at_0_0_m2, six_from_0_2_m4_at_0_0_0]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_m2_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_m2_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_m1_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨-1, -1, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_m2_m2_0, six_from_0_2_m4_at_m2_m2_2, six_from_0_2_m4_at_m2_0_0, six_from_0_2_m4_at_m2_0_2, six_from_0_2_m4_at_0_m2_0, six_from_0_2_m4_at_0_m2_2, six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_0_0_2]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_m2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, 2, -2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_m2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, 2, -2⟩ = ⟨-2 * v.z, 2 * v.y, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_0_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_m1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨-1, 1, -1⟩ =
      ⟨-v.x + v.y - 2 * v.z, v.r + 2 * v.y + v.z, -2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_m2_0_m2, six_from_0_2_m4_at_m2_0_0, six_from_0_2_m4_at_m2_2_m2, six_from_0_2_m4_at_m2_2_0, six_from_0_2_m4_at_0_0_m2, six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_0_2_m2, six_from_0_2_m4_at_0_2_0]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_m2_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨-2, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_0_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨0, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_m1_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨-1, 1, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_m2_0_0, six_from_0_2_m4_at_m2_0_2, six_from_0_2_m4_at_m2_2_0, six_from_0_2_m4_at_m2_2_2, six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_0_0_2, six_from_0_2_m4_at_0_2_0, six_from_0_2_m4_at_0_2_2]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_2_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_2_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, 0, -2⟩ = ⟨-v.x + v.y, v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_2_m4_at_2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_1_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨1, -1, -1⟩ =
      ⟨-v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_0_m2_m2, six_from_0_2_m4_at_0_m2_0, six_from_0_2_m4_at_0_0_m2, six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_2_m2_m2, six_from_0_2_m4_at_2_m2_0, six_from_0_2_m4_at_2_0_m2, six_from_0_2_m4_at_2_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_2_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_2_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_1_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨1, -1, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_0_m2_0, six_from_0_2_m4_at_0_m2_2, six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_0_0_2, six_from_0_2_m4_at_2_m2_0, six_from_0_2_m4_at_2_m2_2, six_from_0_2_m4_at_2_0_0, six_from_0_2_m4_at_2_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m4_at_2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, 2, -2⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨1, 1, -1⟩ =
      ⟨-2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y, -2 * v.r - v.x - v.y - 2 * v.z, v.r - 2 * v.x + 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_0_0_m2, six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_0_2_m2, six_from_0_2_m4_at_0_2_0, six_from_0_2_m4_at_2_0_m2, six_from_0_2_m4_at_2_0_0, six_from_0_2_m4_at_2_2_m2, six_from_0_2_m4_at_2_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m4_at_2_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -4⟩ v) ⟨2, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m4_at_1_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v) ⟨1, 1, 1⟩ =
      ⟨0, 0, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m4_at_0_0_0, six_from_0_2_m4_at_0_0_2, six_from_0_2_m4_at_0_2_0, six_from_0_2_m4_at_0_2_2, six_from_0_2_m4_at_2_0_0, six_from_0_2_m4_at_2_0_2, six_from_0_2_m4_at_2_2_0, six_from_0_2_m4_at_2_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem twelve_from_0_2_m4_at_0_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -4⟩ v))
      ⟨0, 0, 0⟩ =
      ⟨-2 * v.r - 2 * v.x - 2 * v.y - 4 * v.z, 2 * v.r - 2 * v.x + 4 * v.y - 2 * v.z, -4 * v.x + 2 * v.y - 4 * v.z, 4 * v.r + 4 * v.y + 2 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_2_m4_at_m1_m1_m1, nine_from_0_2_m4_at_m1_m1_1, nine_from_0_2_m4_at_m1_1_m1, nine_from_0_2_m4_at_m1_1_1, nine_from_0_2_m4_at_1_m1_m1, nine_from_0_2_m4_at_1_m1_1, nine_from_0_2_m4_at_1_1_m1, nine_from_0_2_m4_at_1_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_0_m4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_m4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -4, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_m2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -2, -2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_2_m4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, -4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_m4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, -4, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_m2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, -2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, -2, -2⟩ = ⟨v.x - v.y, -v.r - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_0_0_0_at_1_m3_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨1, -3, -3⟩ =
      ⟨v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z, -v.x + v.y, v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_0_m4_m4, six_from_0_0_0_at_0_m4_m2, six_from_0_0_0_at_0_m2_m4, six_from_0_0_0_at_0_m2_m2, six_from_0_0_0_at_2_m4_m4, six_from_0_0_0_at_2_m4_m2, six_from_0_0_0_at_2_m2_m4, six_from_0_0_0_at_2_m2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_0_m4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_m4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, -4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, -2, 0⟩ = ⟨2 * v.r + 2 * v.z, 2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_0_0_at_1_m3_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨1, -3, -1⟩ =
      ⟨-v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_0_m4_m2, six_from_0_0_0_at_0_m4_0, six_from_0_0_0_at_0_m2_m2, six_from_0_0_0_at_0_m2_0, six_from_0_0_0_at_2_m4_m2, six_from_0_0_0_at_2_m4_0, six_from_0_0_0_at_2_m2_m2, six_from_0_0_0_at_2_m2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_0_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, -2⟩ = ⟨2 * v.z, -2 * v.y, -v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_2_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 0, -2⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_0_0_at_1_m1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨1, -1, -3⟩ =
      ⟨-2 * v.r - 2 * v.y, -2 * v.x - 2 * v.z, -v.r + 2 * v.x - 2 * v.y + v.z, -2 * v.r - v.x - v.y - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_0_m2_m4, six_from_0_0_0_at_0_m2_m2, six_from_0_0_0_at_0_0_m4, six_from_0_0_0_at_0_0_m2, six_from_0_0_0_at_2_m2_m4, six_from_0_0_0_at_2_m2_m2, six_from_0_0_0_at_2_0_m4, six_from_0_0_0_at_2_0_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = ⟨4 * v.x, -4 * v.r, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z, 2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_from_0_0_0_at_1_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨1, -1, -1⟩ =
      ⟨6 * v.x - 2 * v.z, -6 * v.r + 2 * v.y, 2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_0_m2_m2, six_from_0_0_0_at_0_m2_0, six_from_0_0_0_at_0_0_m2, six_from_0_0_0_at_0_0_0, six_from_0_0_0_at_2_m2_m2, six_from_0_0_0_at_2_m2_0, six_from_0_0_0_at_2_0_m2, six_from_0_0_0_at_2_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_0_0_0_at_0_m2_m2_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v))
      ⟨0, -2, -2⟩) =
      ⟨0, 0, 4 * v.r - 4 * v.x - 4 * v.y, 4 * v.r + 4 * v.x - 4 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_0_0_at_1_m3_m3, nine_from_0_0_0_at_1_m3_m1, nine_from_0_0_0_at_1_m1_m3, nine_from_0_0_0_at_1_m1_m1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_m2_m2_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -2, -2⟩ v) ⟨0, 0, 0⟩ = ⟨-v.x - v.y, v.r - v.z, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem runThrough_undoFirstA (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L undoFirstA ψ = runThrough L APFSib.Holonomy.threeTicks (runThrough L APFSib.Holonomy.nineTicks
      (onlyAt ⟨0, 2, -4⟩ (APFPaper6.MarkWorld.partOn false (runThrough L APFSib.Holonomy.nineTicks
        (onlyAt ⟨-1, -1, -1⟩ (APFPaper6.MarkWorld.partOn false
          (runThrough L APFSib.Holonomy.threeTicks ψ ⟨-1, -1, -1⟩))) ⟨0, 2, -4⟩)))) := by
  simp only [undoFirstA, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem runThrough_undoFirstB (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L undoFirstB ψ = sixTicksThrough L (onlyAt ⟨0, 0, 0⟩ (APFPaper6.MarkWorld.partOn true
      (sixTicksThrough L (onlyAt ⟨0, -2, -2⟩ (APFPaper6.MarkWorld.partOn false
        (runThrough L APFSib.Holonomy.threeTicks (runThrough L APFSib.Holonomy.nineTicks ψ) ⟨0, -2, -2⟩)))
        ⟨0, 0, 0⟩))) := by
  simp only [undoFirstB, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making,
    APFOne.TieLoop.runThrough_sixTickList]

theorem undoA_read_at_the_origin (v : Num4) :
    runThrough tubeFormLinks undoFirstA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨-2 * v.r - 4 * v.x + 4 * v.y - 2 * v.z, 4 * v.r - 2 * v.x + 2 * v.y + 4 * v.z,
        2 * v.r - 4 * v.x + 4 * v.y + 2 * v.z, 4 * v.r + 2 * v.x - 2 * v.y + 4 * v.z⟩ := by
  rw [runThrough_undoFirstA, three_from_0_0_0_at_m1_m1_m1, nine_from_m1_m1_m1_at_0_2_m4,
    twelve_from_0_2_m4_at_0_0_0]
  ext <;> simp <;> ring

theorem undoB_read_at_the_origin (v : Num4) :
    runThrough tubeFormLinks undoFirstB (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨-16 * v.r - 16 * v.x + 16 * v.z, 16 * v.r - 16 * v.x - 16 * v.y, 16 * v.x + 8 * v.y - 8 * v.z,
        -16 * v.r + 8 * v.y + 8 * v.z⟩ := by
  rw [runThrough_undoFirstB, twelve_from_0_0_0_at_0_m2_m2_against, six_from_0_m2_m2_at_0_0_0,
    six_from_0_0_0_at_0_0_0]
  ext <;> simp [APFPaper6.MarkWorld.partOn] <;> ring

theorem undoA_acts_at_the_origin_by_its_matrix (v : Num4) :
    cpart (runThrough tubeFormLinks undoFirstA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = undoMatA *ᵥ cpart v := by
  rw [undoA_read_at_the_origin]
  ext i
  fin_cases i <;> simp [cpart, undoMatA, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoB_acts_at_the_origin_by_its_matrix (v : Num4) :
    cpart (runThrough tubeFormLinks undoFirstB (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = undoMatB *ᵥ cpart v := by
  rw [undoB_read_at_the_origin]
  ext i
  fin_cases i <;> simp [cpart, undoMatB, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem both_ways_words_act_by_two_matrices (l : List OneStep) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ v : Num4, cpart (runThrough tubeFormLinks l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = M *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks l
      (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) =
        (secondM F00 * firstM M) *ᵥ toC J := by
  rw [both_ways_words_from_both_ways_at_a_place,
    APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks sixTickList (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩)
      F00 six_ticks_at_the_class_place_00,
    APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) M hM,
    Matrix.mulVec_mulVec]

theorem a_segment_on_opposite_corners (l : List OneStep) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ v : Num4, cpart (runThrough tubeFormLinks l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = M *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (tieSegment l J) (0, 1) = M 0 0 * (-2 - 2 * I) * toC J (0, 1) + M 0 1 * (2 + 2 * I) * toC J (1, 0) ∧
      toC (tieSegment l J) (1, 0) = M 1 1 * (-4 * I) * toC J (1, 0) ∧
      toC (tieSegment l J) (0, 0) = 0 ∧ toC (tieSegment l J) (1, 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := APFOne.TieLoop.the_pair_making_on_opposite_sides_keeps_two_corners
    (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks l
      (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)
  refine ⟨?_, ?_, h3, h4⟩
  · rw [tieSegment, h1, both_ways_words_act_by_two_matrices l M hM, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]
    simp [F00]
  · rw [tieSegment, h2, both_ways_words_act_by_two_matrices l M hM, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]
    simp [F00]

theorem the_tie_repeat_is_a_segment (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TieLoop.tieRepeat J = tieSegment APFOne.TieLoop.tieFirstWord J := rfl

theorem the_tie_repeat_on_opposite_corners (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0)
    (h11 : toC J (1, 1) = 0) :
    toC (APFOne.TieLoop.tieRepeat J) (0, 1) = (-12 - 4 * I) * toC J (0, 1) + (-12 + 4 * I) * toC J (1, 0) ∧
      toC (APFOne.TieLoop.tieRepeat J) (1, 0) = (12 - 4 * I) * toC J (1, 0) ∧
      toC (APFOne.TieLoop.tieRepeat J) (0, 0) = 0 ∧ toC (APFOne.TieLoop.tieRepeat J) (1, 1) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := a_segment_on_opposite_corners _ _
    APFOne.TieLoop.the_first_ways_word_acts_at_the_origin_by_its_matrix J h00 h11
  rw [the_tie_repeat_is_a_segment]
  refine ⟨?_, ?_, k3, k4⟩
  · rw [k1]; simp [APFOne.TieLoop.tieFirstMat]; apply Complex.ext <;> simp <;> ring
  · rw [k2]; simp [APFOne.TieLoop.tieFirstMat]; apply Complex.ext <;> simp <;> ring

theorem the_undoing_word_after_the_tie_repeat_is_minus_10240_times_the_joint (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (0, 1) = -10240 * toC J (0, 1) ∧
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (1, 0) = -10240 * toC J (1, 0) ∧
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (0, 0) = 0 ∧
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (1, 1) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := the_tie_repeat_on_opposite_corners J h00 h11
  obtain ⟨b1, b2, b3, b4⟩ := a_segment_on_opposite_corners undoFirstB undoMatB undoB_acts_at_the_origin_by_its_matrix
    (APFOne.TieLoop.tieRepeat J) k3 k4
  obtain ⟨a1, a2, a3, a4⟩ := a_segment_on_opposite_corners undoFirstA undoMatA undoA_acts_at_the_origin_by_its_matrix
    (tieSegment undoFirstB (APFOne.TieLoop.tieRepeat J)) b3 b4
  unfold tieUndo
  refine ⟨?_, ?_, a3, a4⟩
  · rw [a1, b1, b2, k1, k2]; simp [undoMatA, undoMatB]; apply Complex.ext <;> simp <;> ring
  · rw [a2, b2, k2]; simp [undoMatA, undoMatB]; apply Complex.ext <;> simp <;> ring

theorem the_tie_repeat_after_the_undoing_word_is_minus_10240_times_the_joint (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (0, 1) = -10240 * toC J (0, 1) ∧
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (1, 0) = -10240 * toC J (1, 0) ∧
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (0, 0) = 0 ∧
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (1, 1) = 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := a_segment_on_opposite_corners undoFirstB undoMatB undoB_acts_at_the_origin_by_its_matrix
    J h00 h11
  obtain ⟨a1, a2, a3, a4⟩ := a_segment_on_opposite_corners undoFirstA undoMatA undoA_acts_at_the_origin_by_its_matrix
    (tieSegment undoFirstB J) b3 b4
  obtain ⟨k1, k2, k3, k4⟩ := the_tie_repeat_on_opposite_corners (tieUndo J) a3 a4
  refine ⟨?_, ?_, k3, k4⟩
  · rw [k1]; unfold tieUndo; rw [a1, a2, b1, b2]; simp [undoMatA, undoMatB]; apply Complex.ext <;> simp <;> ring
  · rw [k2]; unfold tieUndo; rw [a2, b2]; simp [undoMatA, undoMatB]; apply Complex.ext <;> simp <;> ring

theorem the_two_maps_on_the_opposite_corners_multiply_to_minus_10240_in_either_order :
    (!![768 - 256 * I, 768 - 256 * I; 0, -768 - 256 * I] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![-12 - 4 * I, -12 + 4 * I; 0, 12 - 4 * I] = (-10240 : ℂ) • 1 ∧
      (!![-12 - 4 * I, -12 + 4 * I; 0, 12 - 4 * I] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![768 - 256 * I, 768 - 256 * I; 0, -768 - 256 * I] = (-10240 : ℂ) • 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> ring

theorem through_the_tie_at_the_origin_an_undoing_word_undoes_the_repeat_up_to_minus_10240 :
    (∀ J : APFPaper6.TwoWays.Joint2, APFOne.TieLoop.tieRepeat J = tieSegment APFOne.TieLoop.tieFirstWord J) ∧
    (∀ v : Num4, cpart (runThrough tubeFormLinks undoFirstA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      undoMatA *ᵥ cpart v) ∧
    (∀ v : Num4, cpart (runThrough tubeFormLinks undoFirstB (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      undoMatB *ᵥ cpart v) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (0, 1) = -10240 * toC J (0, 1) ∧
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (1, 0) = -10240 * toC J (1, 0) ∧
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (0, 0) = 0 ∧
      toC (tieUndo (APFOne.TieLoop.tieRepeat J)) (1, 1) = 0) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (0, 1) = -10240 * toC J (0, 1) ∧
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (1, 0) = -10240 * toC J (1, 0) ∧
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (0, 0) = 0 ∧
      toC (APFOne.TieLoop.tieRepeat (tieUndo J)) (1, 1) = 0) ∧
    ((!![768 - 256 * I, 768 - 256 * I; 0, -768 - 256 * I] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![-12 - 4 * I, -12 + 4 * I; 0, 12 - 4 * I] = (-10240 : ℂ) • 1 ∧
      (!![-12 - 4 * I, -12 + 4 * I; 0, 12 - 4 * I] : Matrix (Fin 2) (Fin 2) ℂ) *
        !![768 - 256 * I, 768 - 256 * I; 0, -768 - 256 * I] = (-10240 : ℂ) • 1) :=
  ⟨the_tie_repeat_is_a_segment, undoA_acts_at_the_origin_by_its_matrix, undoB_acts_at_the_origin_by_its_matrix,
    fun J h00 h11 => the_undoing_word_after_the_tie_repeat_is_minus_10240_times_the_joint J h00 h11,
    fun J h00 h11 => the_tie_repeat_after_the_undoing_word_is_minus_10240_times_the_joint J h00 h11,
    the_two_maps_on_the_opposite_corners_multiply_to_minus_10240_in_either_order⟩

end APFOne.TieUndo
