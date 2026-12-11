/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_every_place_a_tie_word_is_a_ledger_similitude_on_the_whole_two_corner_plane_with_a_turn_of_infinite_order_and_an_undoing_word_is_a_positive_multiple_of_its_adjoint
title: At every place under the tube form, a tie word of two segments is a ledger similitude on the whole two-corner plane, with RᴴR = 2560² and a turn of (3 ± 4i)/5 between the corners, of infinite order; and an undoing word of two segments, the ways exchanged and one closed word inserted, acts there by a positive multiple of the repeat's adjoint, forty or five by class, so the two undo each other in either order up to that scale times 2560²
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 22:06 Pacific: "Amendment E taken as agreed by both seats (Sib's
 refile of 22:01). Proceed: Sib on E-S1, the builder on typing E-B1 at the origin and then at every place by class".
 Amendment E, item E-B1. This seat's note of 21:57 and its script (the words of each class, found by search and
 checked by the full joint simulation at 216 places), and this pass's generator (the reads below, computed outside
 Lean and checked here). Pass 267 (the origin), pass 261 (a segment at a place on the opposite corners) and pass 251
 (a word moved by an even step acts at the moved place by the same matrix; six ticks at every place), used as they
 stand.
status: Theorems about the SUPPLIED world of record under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. The reads: what three, nine, twelve and fifteen ticks of one way carry from one place to another under the tube
    form, at the places the words of the classes (1, 0, 0), (0, 1, 0) and (1, 1, 0) pass through.
 2. At each class place each of the three words acts by its matrix; a word moved by a step with both first
    coordinates even is the word at the moved place; so at every place each word acts by its class's matrix.
 3. At every place a segment with the ways exchanged, on a joint held on the opposite corners, leaves the opposite
    corners only, by a map read off the second way's matrix and the place's six ticks.
 4. At every place, on every joint held on the opposite corners, the repeat multiplies each corner by its class's
    number, and so does the undoing word; the undoing word after the repeat, and the repeat after the undoing word,
    each leave the place's factor times the joint.
 5. As maps of the two opposite corners at every place: the repeat's adjoint times the repeat is 2560² times the
    identity, so the repeat is a ledger similitude on the whole plane; the undoing word's map is the place's scale,
    forty or five, times the repeat's adjoint; the two multiply to the factor, the scale times 2560², in either
    order.
 6. At every place the corners' numbers differ in every power, so the turn between the corners, (3 + 4i)/5 or
    (3 - 4i)/5 by class, is of infinite order.
 7. The theorem of the file joins 2 and 4 to 6 at every place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. The undoing is up to the positive scale
 forty or five times 2560², as call 37 reads clause 15. Row 85's branch-line reading stands until a restatement takes
 the plane. Nothing here says a weight, a state, a share or a ratio is a probability. Nothing here is a gauge group
 or a field.
-/
import Definitions.Def_APFOne_TheTieOnTheWholeTwoCornerPlaneAtEveryPlaceTheRepeatAndItsUndoingWordByClassTheExchangedSegmentAtAPlaceTheirMatricesAndFactors
import Theorems.Thm_APFOne_at_the_origin_a_tie_word_is_a_ledger_similitude_on_the_whole_two_corner_plane_with_a_turn_of_infinite_order_and_an_undoing_word_is_forty_times_its_adjoint
import Theorems.Thm_APFOne_at_every_place_through_the_tie_an_undoing_word_of_two_segments_undoes_the_repeat_in_either_order_up_to_a_real_factor_so_clause_14_reaches_the_tie_at_every_place

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TiePlaneEvery

/-! A. The reads. -/

theorem six_from_1_0_0_at_m1_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_m1_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_m1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 2, -2⟩ = ⟨0, 0, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_0_0_at_0_1_m3 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v)
      ⟨0, 1, -3⟩) = ⟨v.r + 2 * v.x + 2 * v.y + v.z, -2 * v.r + v.x - v.y + 2 * v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_m1_0_m4, six_from_1_0_0_at_m1_0_m2, six_from_1_0_0_at_m1_2_m4, six_from_1_0_0_at_m1_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_0_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨0, -1, -1⟩ = ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_0_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨0, -1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_m3_at_0_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨0, 1, -1⟩ = ⟨-2 * v.z, 2 * v.y, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_0_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨0, 1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_m3_at_2_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, -1, -1⟩ = ⟨-v.r - v.z, -v.x + v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_2_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, -1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_m3_at_2_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, 1, -1⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_2_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, 1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_1_m3_at_1_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, -3⟩ v) ⟨1, 0, 0⟩ =
      ⟨-v.r - v.x - 3 * v.y - v.z, v.r - v.x + v.y - 3 * v.z, -2 * v.r - v.x - v.y - 2 * v.z, v.r - 2 * v.x + 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_m3_at_0_m1_m1, six_from_0_1_m3_at_0_m1_1, six_from_0_1_m3_at_0_1_m1, six_from_0_1_m3_at_0_1_1, six_from_0_1_m3_at_2_m1_m1, six_from_0_1_m3_at_2_m1_1, six_from_0_1_m3_at_2_1_m1, six_from_0_1_m3_at_2_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, -2⟩ = ⟨v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 2, -2⟩ = ⟨-v.r + v.z, -v.x - v.y, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 0, -2⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_3_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 2, -2⟩ = ⟨v.x + v.y, -v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_1_0_0_at_2_1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, 1, -3⟩ =
      ⟨-3 * v.r - v.x - v.y - v.z, v.r - 3 * v.x + v.y - v.z, -2 * v.r - v.x - v.y, v.r - 2 * v.x - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_0_m4, six_from_1_0_0_at_1_0_m2, six_from_1_0_0_at_1_2_m4, six_from_1_0_0_at_1_2_m2, six_from_1_0_0_at_3_0_m4, six_from_1_0_0_at_3_0_m2, six_from_1_0_0_at_3_2_m4, six_from_1_0_0_at_3_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩ = ⟨2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z, -2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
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

theorem six_from_1_0_0_at_3_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_0_0_at_3_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 2, 0⟩ = ⟨-2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_0_0_at_2_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, 1, -1⟩ =
      ⟨-v.r - 5 * v.x - v.y + v.z, 5 * v.r - v.x - v.y - v.z, 3 * v.r + 2 * v.x - 3 * v.z, -2 * v.r + 3 * v.x + 3 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_0_m2, six_from_1_0_0_at_1_0_0, six_from_1_0_0_at_1_2_m2, six_from_1_0_0_at_1_2_0, six_from_1_0_0_at_3_0_m2, six_from_1_0_0_at_3_0_0, six_from_1_0_0_at_3_2_m2, six_from_1_0_0_at_3_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_1_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 4, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 4, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_0_0_at_2_3_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, 3, -3⟩ =
      ⟨2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y, v.r - v.z, v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_2_m4, six_from_1_0_0_at_1_2_m2, six_from_1_0_0_at_1_4_m4, six_from_1_0_0_at_1_4_m2, six_from_1_0_0_at_3_2_m4, six_from_1_0_0_at_3_2_m2, six_from_1_0_0_at_3_4_m4, six_from_1_0_0_at_3_4_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_0_at_1_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_0_at_3_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨3, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_0_0_at_2_3_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨2, 3, -1⟩ =
      ⟨2 * v.x + 2 * v.y, -2 * v.r + 2 * v.z, v.x + v.y, -v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_0_at_1_2_m2, six_from_1_0_0_at_1_2_0, six_from_1_0_0_at_1_4_m2, six_from_1_0_0_at_1_4_0, six_from_1_0_0_at_3_2_m2, six_from_1_0_0_at_3_2_0, six_from_1_0_0_at_3_4_m2, six_from_1_0_0_at_3_4_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_0_0_at_1_2_m2_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v))
      ⟨1, 2, -2⟩) =
      ⟨0, 0, 8 * v.r + 4 * v.x - 8 * v.z, -4 * v.r + 8 * v.x + 8 * v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_0_0_at_2_1_m3, nine_from_1_0_0_at_2_1_m1, nine_from_1_0_0_at_2_3_m3, nine_from_1_0_0_at_2_3_m1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_m1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_m1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_2_m2_at_1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, 0, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, 0, 0⟩ = ⟨-v.x + v.y, v.r + v.z, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_2_m2_at_0_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨0, -1, -1⟩ =
      ⟨-v.r - v.z, -v.x + v.y, -v.r + v.x - v.y - v.z, -v.r - v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_m1_m2_m2, six_from_1_2_m2_at_m1_m2_0, six_from_1_2_m2_at_m1_0_m2, six_from_1_2_m2_at_m1_0_0, six_from_1_2_m2_at_1_m2_m2, six_from_1_2_m2_at_1_m2_0, six_from_1_2_m2_at_1_0_m2, six_from_1_2_m2_at_1_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_m1_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_m1_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_1_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_1_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_2_m2_at_0_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨0, -1, 1⟩ =
      ⟨-v.x + v.y, v.r + v.z, -v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_m1_m2_0, six_from_1_2_m2_at_m1_m2_2, six_from_1_2_m2_at_m1_0_0, six_from_1_2_m2_at_m1_0_2, six_from_1_2_m2_at_1_m2_0, six_from_1_2_m2_at_1_m2_2, six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_1_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_m1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_2_m2_at_m1_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, 2, 0⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, 2, -2⟩ = ⟨2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z, -2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_1_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, 2, 0⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_2_m2_at_0_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨0, 1, -1⟩ =
      ⟨v.r + 2 * v.x - 2 * v.y - v.z, -2 * v.r + v.x + v.y - 2 * v.z, -2 * v.x + 6 * v.z, 2 * v.r - 6 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_m1_0_m2, six_from_1_2_m2_at_m1_0_0, six_from_1_2_m2_at_m1_2_m2, six_from_1_2_m2_at_m1_2_0, six_from_1_2_m2_at_1_0_m2, six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_1_2_m2, six_from_1_2_m2_at_1_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_m1_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨-1, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_1_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨1, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_2_m2_at_0_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨0, 1, 1⟩ =
      ⟨-2 * v.r - v.x - v.y - 2 * v.z, v.r - 2 * v.x + 2 * v.y - v.z, -2 * v.r - 2 * v.y, -2 * v.x - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_m1_0_0, six_from_1_2_m2_at_m1_0_2, six_from_1_2_m2_at_m1_2_0, six_from_1_2_m2_at_m1_2_2, six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_1_0_2, six_from_1_2_m2_at_1_2_0, six_from_1_2_m2_at_1_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_3_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_3_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_3_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, 0, -2⟩ = ⟨2 * v.r + 2 * v.z, 2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_3_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, 0, 0⟩ = ⟨-v.x + v.y, v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_1_2_m2_at_2_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨2, -1, -1⟩ =
      ⟨v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z, -v.x + v.y, v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_1_m2_m2, six_from_1_2_m2_at_1_m2_0, six_from_1_2_m2_at_1_0_m2, six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_3_m2_m2, six_from_1_2_m2_at_3_m2_0, six_from_1_2_m2_at_3_0_m2, six_from_1_2_m2_at_3_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_3_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_2_m2_at_3_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_2_m2_at_2_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨2, -1, 1⟩ =
      ⟨-v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_1_m2_0, six_from_1_2_m2_at_1_m2_2, six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_1_0_2, six_from_1_2_m2_at_3_m2_0, six_from_1_2_m2_at_3_m2_2, six_from_1_2_m2_at_3_0_0, six_from_1_2_m2_at_3_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_3_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_2_m2_at_3_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, 2, 0⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_2_m2_at_2_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨2, 1, -1⟩ =
      ⟨4 * v.r - 2 * v.x - 4 * v.y + 6 * v.z, 2 * v.r + 4 * v.x - 6 * v.y - 4 * v.z, -3 * v.r + 2 * v.x - 3 * v.z, -2 * v.r - 3 * v.x + 3 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_1_0_m2, six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_1_2_m2, six_from_1_2_m2_at_1_2_0, six_from_1_2_m2_at_3_0_m2, six_from_1_2_m2_at_3_0_0, six_from_1_2_m2_at_3_2_m2, six_from_1_2_m2_at_3_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_2_m2_at_3_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, -2⟩ v) ⟨3, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_2_m2_at_2_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v) ⟨2, 1, 1⟩ =
      ⟨-2 * v.r - 2 * v.y, -2 * v.x - 2 * v.z, -2 * v.r + v.x - v.y, -v.r - 2 * v.x - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_2_m2_at_1_0_0, six_from_1_2_m2_at_1_0_2, six_from_1_2_m2_at_1_2_0, six_from_1_2_m2_at_1_2_2, six_from_1_2_m2_at_3_0_0, six_from_1_2_m2_at_3_0_2, six_from_1_2_m2_at_3_2_0, six_from_1_2_m2_at_3_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_2_m2_at_1_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, -2⟩ v))
      ⟨1, 0, 0⟩ =
      ⟨-4 * v.x - 4 * v.y + 4 * v.z, 4 * v.r - 4 * v.y - 4 * v.z, -4 * v.x + 8 * v.z, 4 * v.r - 8 * v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_2_m2_at_0_m1_m1, nine_from_1_2_m2_at_0_m1_1, nine_from_1_2_m2_at_0_1_m1, nine_from_1_2_m2_at_0_1_1, nine_from_1_2_m2_at_2_m1_m1, nine_from_1_2_m2_at_2_m1_1, nine_from_1_2_m2_at_2_1_m1, nine_from_1_2_m2_at_2_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_2_m1_m5 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, -1, -5⟩ = ⟨v.r + v.z, v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_m3_at_2_m1_m3 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, -1, -3⟩ = ⟨-2 * v.x + 2 * v.y, 2 * v.r + 2 * v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_2_1_m5 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, 1, -5⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m3_at_2_1_m3 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -3⟩ v) ⟨2, 1, -3⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_0_1_m3_at_1_0_m4 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, -3⟩ v)
      ⟨1, 0, -4⟩) = ⟨0, 0, 2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_m3_at_2_m1_m5, six_from_0_1_m3_at_2_m1_m3, six_from_0_1_m3_at_2_1_m5, six_from_0_1_m3_at_2_1_m3]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_1_0_m4_at_m1_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -4⟩ v) ⟨-1, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_0_m4_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -4⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m4_at_m1_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -4⟩ v) ⟨-1, 2, -4⟩ = ⟨0, 0, -2 * v.x - 2 * v.y, 2 * v.r - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m4_at_m1_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -4⟩ v) ⟨-1, 2, -2⟩ = ⟨0, 0, -v.r + v.z, -v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_0_m4_at_0_1_m3 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, -4⟩ v)
      ⟨0, 1, -3⟩) = ⟨v.r - 2 * v.x - 2 * v.y + v.z, 2 * v.r + v.x - v.y - 2 * v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_m4_at_m1_0_m4, six_from_1_0_m4_at_m1_0_m2, six_from_1_0_m4_at_m1_2_m4, six_from_1_0_m4_at_m1_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_2_m1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, -1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, -1, -2⟩ = ⟨v.r + v.z, v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_2_1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, 1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨2, 1, -2⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_1_0_at_1_0_m3 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v)
      ⟨1, 0, -3⟩) = ⟨0, 0, -v.r + 2 * v.x - 2 * v.y + v.z, -2 * v.r - v.x - v.y - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_2_m1_m4, six_from_0_1_0_at_2_m1_m2, six_from_0_1_0_at_2_1_m4, six_from_0_1_0_at_2_1_m2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_m1_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 0, -1⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_m1_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_m3_at_m1_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 2, -1⟩ = ⟨0, 0, -v.r + v.z, -v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_m1_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 2, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_m3_at_1_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨1, 0, -1⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_1_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨1, 0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_m3_at_1_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨1, 2, -1⟩ = ⟨-v.r + v.z, -v.x - v.y, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_1_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨1, 2, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_0_m3_at_0_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, -3⟩ v) ⟨0, 1, 0⟩ =
      ⟨-2 * v.r + v.x - v.y + 2 * v.z, -v.r - 2 * v.x - 2 * v.y - v.z, -v.r + 3 * v.x - v.y + v.z, -3 * v.r - v.x - v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_m3_at_m1_0_m1, six_from_1_0_m3_at_m1_0_1, six_from_1_0_m3_at_m1_2_m1, six_from_1_0_m3_at_m1_2_1, six_from_1_0_m3_at_1_0_m1, six_from_1_0_m3_at_1_0_1, six_from_1_0_m3_at_1_2_m1, six_from_1_0_m3_at_1_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_m2_m3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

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
  ext <;> simp; ring

theorem six_from_0_1_0_at_0_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_m3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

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

theorem nine_from_0_1_0_at_m1_m2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, -2, 1⟩ =
      ⟨v.x - v.y, -v.r - v.z, 2 * v.x - 2 * v.y, -2 * v.r - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_m2_m3_0, six_from_0_1_0_at_m2_m3_2, six_from_0_1_0_at_m2_m1_0, six_from_0_1_0_at_m2_m1_2, six_from_0_1_0_at_0_m3_0, six_from_0_1_0_at_0_m3_2, six_from_0_1_0_at_0_m1_0, six_from_0_1_0_at_0_m1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_m3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_m2_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_1_0_at_0_m3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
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

theorem nine_from_0_1_0_at_m1_m2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, -2, 3⟩ =
      ⟨-v.r - v.z, -v.x + v.y, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_0_at_m2_m3_2, six_from_0_1_0_at_m2_m3_4, six_from_0_1_0_at_m2_m1_2, six_from_0_1_0_at_m2_m1_4, six_from_0_1_0_at_0_m3_2, six_from_0_1_0_at_0_m3_4, six_from_0_1_0_at_0_m1_2, six_from_0_1_0_at_0_m1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_0_at_m2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_1_0_at_m2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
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

theorem six_from_0_1_0_at_m2_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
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

theorem twelve_from_0_1_0_at_0_m1_2_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v))
      ⟨0, -1, 2⟩) =
      ⟨8 * v.r - 4 * v.y + 8 * v.z, 8 * v.x - 8 * v.y - 4 * v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_1_0_at_m1_m2_1, nine_from_0_1_0_at_m1_m2_3, nine_from_0_1_0_at_m1_0_1, nine_from_0_1_0_at_m1_0_3]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_m2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_m2_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, -1, 0⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_m2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_m2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, 1, 0⟩ = ⟨0, 0, v.x + v.y, -v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_m1_2_at_0_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_0_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, -1, 0⟩ = ⟨2 * v.z, -2 * v.y, v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_0_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_0_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, 1, 0⟩ = ⟨-v.x - v.y, v.r - v.z, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_m1_2_at_m1_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨-1, 0, -1⟩ =
      ⟨v.x + v.y + 2 * v.z, -v.r - 2 * v.y + v.z, 2 * v.x + 2 * v.z, -2 * v.r - 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_m2_m1_m2, six_from_0_m1_2_at_m2_m1_0, six_from_0_m1_2_at_m2_1_m2, six_from_0_m1_2_at_m2_1_0, six_from_0_m1_2_at_0_m1_m2, six_from_0_m1_2_at_0_m1_0, six_from_0_m1_2_at_0_1_m2, six_from_0_m1_2_at_0_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_m2_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_m1_2_at_m2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, 1, 2⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_0_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, -1, 2⟩ = ⟨4 * v.x, -4 * v.r, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_0_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_m1_2_at_m1_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨-1, 0, 1⟩ =
      ⟨3 * v.r - 2 * v.y - 3 * v.z, 3 * v.x + 3 * v.y - 2 * v.z, -6 * v.r - 4 * v.x + 2 * v.y + 4 * v.z, 4 * v.r - 6 * v.x - 4 * v.y + 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_m2_m1_0, six_from_0_m1_2_at_m2_m1_2, six_from_0_m1_2_at_m2_1_0, six_from_0_m1_2_at_m2_1_2, six_from_0_m1_2_at_0_m1_0, six_from_0_m1_2_at_0_m1_2, six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_0_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_m2_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_m2_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_0_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_0_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_m1_2_at_m1_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨-1, 2, -1⟩ =
      ⟨-v.x - v.y, v.r - v.z, v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_m2_1_m2, six_from_0_m1_2_at_m2_1_0, six_from_0_m1_2_at_m2_3_m2, six_from_0_m1_2_at_m2_3_0, six_from_0_m1_2_at_0_1_m2, six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_0_3_m2, six_from_0_m1_2_at_0_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_m2_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨-2, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_0_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨0, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_m1_2_at_m1_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨-1, 2, 1⟩ =
      ⟨-v.r + v.z, -v.x - v.y, -v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_m2_1_0, six_from_0_m1_2_at_m2_1_2, six_from_0_m1_2_at_m2_3_0, six_from_0_m1_2_at_m2_3_2, six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_0_1_2, six_from_0_m1_2_at_0_3_0, six_from_0_m1_2_at_0_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_2_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, -1, 0⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, 1, 0⟩ = ⟨v.x + v.y, -v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_0_m1_2_at_1_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨1, 0, -1⟩ =
      ⟨-2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y, 2 * v.r - v.x + v.y - 2 * v.z, v.r + 2 * v.x + 2 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_0_m1_m2, six_from_0_m1_2_at_0_m1_0, six_from_0_m1_2_at_0_1_m2, six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_2_m1_m2, six_from_0_m1_2_at_2_m1_0, six_from_0_m1_2_at_2_1_m2, six_from_0_m1_2_at_2_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_2_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_m1_2_at_2_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, 1, 2⟩ = ⟨-2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_m1_2_at_1_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨1, 0, 1⟩ =
      ⟨6 * v.r - 2 * v.y, 6 * v.x - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r - v.x + v.y + 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_0_m1_0, six_from_0_m1_2_at_0_m1_2, six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_0_1_2, six_from_0_m1_2_at_2_m1_0, six_from_0_m1_2_at_2_m1_2, six_from_0_m1_2_at_2_1_0, six_from_0_m1_2_at_2_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_2_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_m1_2_at_2_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_m1_2_at_1_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨1, 2, -1⟩ =
      ⟨-v.r + v.x + v.y + v.z, -v.r - v.x - v.y + v.z, -v.r + v.z, -v.x - v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_0_1_m2, six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_0_3_m2, six_from_0_m1_2_at_0_3_0, six_from_0_m1_2_at_2_1_m2, six_from_0_m1_2_at_2_1_0, six_from_0_m1_2_at_2_3_m2, six_from_0_m1_2_at_2_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_m1_2_at_2_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, -1, 2⟩ v) ⟨2, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_m1_2_at_1_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v) ⟨1, 2, 1⟩ =
      ⟨-v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z, -v.x - v.y, v.r - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_m1_2_at_0_1_0, six_from_0_m1_2_at_0_1_2, six_from_0_m1_2_at_0_3_0, six_from_0_m1_2_at_0_3_2, six_from_0_m1_2_at_2_1_0, six_from_0_m1_2_at_2_1_2, six_from_0_m1_2_at_2_3_0, six_from_0_m1_2_at_2_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_0_m1_2_at_0_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, -1, 2⟩ v))
      ⟨0, 1, 0⟩ =
      ⟨8 * v.r - 4 * v.y, 8 * v.x - 4 * v.z, 4 * v.r + 4 * v.x - 4 * v.y, -4 * v.r + 4 * v.x - 4 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_m1_2_at_m1_0_m1, nine_from_0_m1_2_at_m1_0_1, nine_from_0_m1_2_at_m1_2_m1, nine_from_0_m1_2_at_m1_2_1, nine_from_0_m1_2_at_1_0_m1, nine_from_0_m1_2_at_1_0_1, nine_from_0_m1_2_at_1_2_m1, nine_from_0_m1_2_at_1_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_m1_0_m5 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 0, -5⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_0_m3_at_m1_0_m3 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 0, -3⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_0_m3_at_m1_2_m5 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 2, -5⟩ = ⟨0, 0, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_0_m3_at_m1_2_m3 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, -3⟩ v) ⟨-1, 2, -3⟩ = ⟨0, 0, -2 * v.x - 2 * v.y, 2 * v.r - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_0_m3_at_0_1_m4 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, -3⟩ v)
      ⟨0, 1, -4⟩) = ⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_0_m3_at_m1_0_m5, six_from_1_0_m3_at_m1_0_m3, six_from_1_0_m3_at_m1_2_m5, six_from_1_0_m3_at_m1_2_m3]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_1_m4_at_2_m1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -4⟩ v) ⟨2, -1, -4⟩ = ⟨-2 * v.x + 2 * v.y, 2 * v.r + 2 * v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m4_at_2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -4⟩ v) ⟨2, -1, -2⟩ = ⟨-v.r - v.z, -v.x + v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_1_m4_at_2_1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -4⟩ v) ⟨2, 1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_1_m4_at_2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, -4⟩ v) ⟨2, 1, -2⟩ = ⟨-v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_1_m4_at_1_0_m3 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, -4⟩ v)
      ⟨1, 0, -3⟩) = ⟨0, 0, -v.r - 2 * v.x + 2 * v.y + v.z, 2 * v.r - v.x - v.y + 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_1_m4_at_2_m1_m4, six_from_0_1_m4_at_2_m1_m2, six_from_0_1_m4_at_2_1_m4, six_from_0_1_m4_at_2_1_m2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_m1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, -1, 2⟩ = ⟨0, 0, v.r + v.z, v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_m1_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, -1, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_m1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 2⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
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

theorem nine_from_1_1_0_at_0_0_3 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v)
      ⟨0, 0, 3⟩) = ⟨v.r - 2 * v.x + 2 * v.y - v.z, 2 * v.r + v.x + v.y + 2 * v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_m1_m1_2, six_from_1_1_0_at_m1_m1_4, six_from_1_1_0_at_m1_1_2, six_from_1_1_0_at_m1_1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_0_3_at_0_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨0, 0, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_3_at_0_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨0, 0, 1⟩ = ⟨2 * v.z, -2 * v.y, -v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_3_at_0_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨0, 2, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_3_at_0_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨0, 2, 1⟩ = ⟨-v.x - v.y, v.r - v.z, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_0_3_at_2_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨2, 0, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_3_at_2_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨2, 0, 1⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_3_at_2_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨2, 2, -1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_3_at_2_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 3⟩ v) ⟨2, 2, 1⟩ = ⟨-v.r + v.z, -v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_0_3_at_1_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 3⟩ v) ⟨1, 1, 0⟩ =
      ⟨v.r - v.x + 3 * v.y - v.z, v.r + v.x + v.y + 3 * v.z, 2 * v.r - v.x + v.y - 2 * v.z, v.r + 2 * v.x + 2 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_3_at_0_0_m1, six_from_0_0_3_at_0_0_1, six_from_0_0_3_at_0_2_m1, six_from_0_0_3_at_0_2_1, six_from_0_0_3_at_2_0_m1, six_from_0_0_3_at_2_0_1, six_from_0_0_3_at_2_2_m1, six_from_0_0_3_at_2_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_1_m3_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -3, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_m3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_m1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -1, -2⟩ = ⟨v.r + v.z, v.x - v.y, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_1_0_at_3_m3_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, -3, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_3_m3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, -3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_3_m1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, -1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_3_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, -1, -2⟩ = ⟨v.x - v.y, -v.r - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_1_1_0_at_2_m2_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨2, -2, -3⟩ =
      ⟨2 * v.x - 2 * v.y, -2 * v.r - 2 * v.z, v.x - v.y, -v.r - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_1_m3_m4, six_from_1_1_0_at_1_m3_m2, six_from_1_1_0_at_1_m1_m4, six_from_1_1_0_at_1_m1_m2, six_from_1_1_0_at_3_m3_m4, six_from_1_1_0_at_3_m3_m2, six_from_1_1_0_at_3_m1_m4, six_from_1_1_0_at_3_m1_m2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_1_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_3_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, -3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_3_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, -1, 0⟩ = ⟨2 * v.r + 2 * v.z, 2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_1_0_at_2_m2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨2, -2, -1⟩ =
      ⟨2 * v.r + 2 * v.z, 2 * v.x - 2 * v.y, v.r + v.z, v.x - v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_1_m3_m2, six_from_1_1_0_at_1_m3_0, six_from_1_1_0_at_1_m1_m2, six_from_1_1_0_at_1_m1_0, six_from_1_1_0_at_3_m3_m2, six_from_1_1_0_at_3_m3_0, six_from_1_1_0_at_3_m1_m2, six_from_1_1_0_at_3_m1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_1_1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, -2⟩ = ⟨-v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_0_at_3_1_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, 1, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_0_at_3_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, 1, -2⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_1_0_at_2_0_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨2, 0, -3⟩ =
      ⟨-v.r - 3 * v.x - v.y - v.z, 3 * v.r - v.x + v.y - v.z, -v.r - 2 * v.x - v.z, 2 * v.r - v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_1_m1_m4, six_from_1_1_0_at_1_m1_m2, six_from_1_1_0_at_1_1_m4, six_from_1_1_0_at_1_1_m2, six_from_1_1_0_at_3_m1_m4, six_from_1_1_0_at_3_m1_m2, six_from_1_1_0_at_3_1_m4, six_from_1_1_0_at_3_1_m2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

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

theorem six_from_1_1_0_at_3_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨3, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_1_1_0_at_2_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨2, 0, -1⟩ =
      ⟨-5 * v.r - v.x + v.y - v.z, v.r - 5 * v.x + v.y + v.z, 2 * v.r + 3 * v.x - 3 * v.y, -3 * v.r + 2 * v.x - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_0_at_1_m1_m2, six_from_1_1_0_at_1_m1_0, six_from_1_1_0_at_1_1_m2, six_from_1_1_0_at_1_1_0, six_from_1_1_0_at_3_m1_m2, six_from_1_1_0_at_3_m1_0, six_from_1_1_0_at_3_1_m2, six_from_1_1_0_at_3_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_1_0_at_1_m1_m2_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v))
      ⟨1, -1, -2⟩) =
      ⟨0, 0, 8 * v.r - 4 * v.x + 8 * v.z, 4 * v.r + 8 * v.x - 8 * v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_1_0_at_2_m2_m3, nine_from_1_1_0_at_2_m2_m1, nine_from_1_1_0_at_2_0_m3, nine_from_1_1_0_at_2_0_m1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_m1_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_m1_m2_at_m1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, -1, 0⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_m1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, 1, -2⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_m1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, 1, 0⟩ = ⟨0, 0, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_m1_m2_at_1_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, -1, -2⟩ = ⟨-2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, -1, 0⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, 1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, 1, 0⟩ = ⟨-v.x - v.y, v.r - v.z, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_1_m1_m2_at_0_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨0, 0, -1⟩ =
      ⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r + 6 * v.y, -2 * v.x + 6 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_m1_m1_m2, six_from_1_m1_m2_at_m1_m1_0, six_from_1_m1_m2_at_m1_1_m2, six_from_1_m1_m2_at_m1_1_0, six_from_1_m1_m2_at_1_m1_m2, six_from_1_m1_m2_at_1_m1_0, six_from_1_m1_m2_at_1_1_m2, six_from_1_m1_m2_at_1_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_m1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_m1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_m2_at_0_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨0, 0, 1⟩ =
      ⟨-v.r - 2 * v.x - 2 * v.y - v.z, 2 * v.r - v.x + v.y - 2 * v.z, -2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_m1_m1_0, six_from_1_m1_m2_at_m1_m1_2, six_from_1_m1_m2_at_m1_1_0, six_from_1_m1_m2_at_m1_1_2, six_from_1_m1_m2_at_1_m1_0, six_from_1_m1_m2_at_1_m1_2, six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_1_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_m1_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_m1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_1_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_m2_at_0_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨0, 2, -1⟩ =
      ⟨-v.x - v.y, v.r - v.z, v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_m1_1_m2, six_from_1_m1_m2_at_m1_1_0, six_from_1_m1_m2_at_m1_3_m2, six_from_1_m1_m2_at_m1_3_0, six_from_1_m1_m2_at_1_1_m2, six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_1_3_m2, six_from_1_m1_m2_at_1_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_m1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨-1, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨1, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_m2_at_0_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨0, 2, 1⟩ =
      ⟨-v.r + v.z, -v.x - v.y, -v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_m1_1_0, six_from_1_m1_m2_at_m1_1_2, six_from_1_m1_m2_at_m1_3_0, six_from_1_m1_m2_at_m1_3_2, six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_1_1_2, six_from_1_m1_m2_at_1_3_0, six_from_1_m1_m2_at_1_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_3_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, -1, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_m1_m2_at_3_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, -1, 0⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_3_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, 1, -2⟩ = ⟨-2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_3_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, 1, 0⟩ = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_1_m1_m2_at_2_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨2, 0, -1⟩ =
      ⟨-2 * v.r + 4 * v.x + 6 * v.y - 4 * v.z, -4 * v.r - 2 * v.x + 4 * v.y + 6 * v.z, 2 * v.r - 3 * v.x - 3 * v.y, 3 * v.r + 2 * v.x - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_1_m1_m2, six_from_1_m1_m2_at_1_m1_0, six_from_1_m1_m2_at_1_1_m2, six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_3_m1_m2, six_from_1_m1_m2_at_3_m1_0, six_from_1_m1_m2_at_3_1_m2, six_from_1_m1_m2_at_3_1_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_3_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_3_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_m2_at_2_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨2, 0, 1⟩ =
      ⟨-2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y, v.r - 2 * v.x - v.z, 2 * v.r + v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_1_m1_0, six_from_1_m1_m2_at_1_m1_2, six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_1_1_2, six_from_1_m1_m2_at_3_m1_0, six_from_1_m1_m2_at_3_m1_2, six_from_1_m1_m2_at_3_1_0, six_from_1_m1_m2_at_3_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_3_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, 3, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_m1_m2_at_3_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_m2_at_2_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨2, 2, -1⟩ =
      ⟨-v.r + v.x + v.y + v.z, -v.r - v.x - v.y + v.z, -v.r + v.z, -v.x - v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_1_1_m2, six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_1_3_m2, six_from_1_m1_m2_at_1_3_0, six_from_1_m1_m2_at_3_1_m2, six_from_1_m1_m2_at_3_1_0, six_from_1_m1_m2_at_3_3_m2, six_from_1_m1_m2_at_3_3_0]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_m1_m2_at_3_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, -2⟩ v) ⟨3, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFOne.TiePlane.iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_m1_m2_at_2_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v) ⟨2, 2, 1⟩ =
      ⟨-v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z, -v.x - v.y, v.r - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_m1_m2_at_1_1_0, six_from_1_m1_m2_at_1_1_2, six_from_1_m1_m2_at_1_3_0, six_from_1_m1_m2_at_1_3_2, six_from_1_m1_m2_at_3_1_0, six_from_1_m1_m2_at_3_1_2, six_from_1_m1_m2_at_3_3_0, six_from_1_m1_m2_at_3_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_1_m1_m2_at_1_1_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, -2⟩ v))
      ⟨1, 1, 0⟩ =
      ⟨4 * v.x - 4 * v.y - 4 * v.z, -4 * v.r + 4 * v.y - 4 * v.z, 4 * v.x - 8 * v.z, -4 * v.r + 8 * v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_1_m1_m2_at_0_0_m1, nine_from_1_m1_m2_at_0_0_1, nine_from_1_m1_m2_at_0_2_m1, nine_from_1_m1_m2_at_0_2_1, nine_from_1_m1_m2_at_2_0_m1, nine_from_1_m1_m2_at_2_0_1, nine_from_1_m1_m2_at_2_2_m1, nine_from_1_m1_m2_at_2_2_1]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem three_from_0_0_3_at_m1_m1_2 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 0, 3⟩ v)
      ⟨-1, -1, 2⟩) = ⟨0, 0, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -3, 0⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_m1_m1_2_at_m3_m3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -3, 2⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -1, 0⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_m1_m1_2_at_m1_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -3, 0⟩ = ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m1_m3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -1, 0⟩ = ⟨-v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -1, 2⟩ = ⟨-2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_m1_m1_2_at_m2_m2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, -2, 1⟩ =
      ⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, 3 * v.r + v.x + 3 * v.y + 3 * v.z, -v.r + 3 * v.x - 3 * v.y + 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_m3_0, six_from_m1_m1_2_at_m3_m3_2, six_from_m1_m1_2_at_m3_m1_0, six_from_m1_m1_2_at_m3_m1_2, six_from_m1_m1_2_at_m1_m3_0, six_from_m1_m1_2_at_m1_m3_2, six_from_m1_m1_2_at_m1_m1_0, six_from_m1_m1_2_at_m1_m1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_m3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -3, 4⟩ = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_m1_m1_2_at_m3_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -1, 4⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m1_m3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -3, 4⟩ = ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m1_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -1, 4⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_m1_m1_2_at_m2_m2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, -2, 3⟩ =
      ⟨v.r + 2 * v.x - 2 * v.y - v.z, -2 * v.r + v.x + v.y - 2 * v.z, -v.r + 3 * v.x - 3 * v.y + 3 * v.z, -3 * v.r - v.x - 3 * v.y - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_m3_2, six_from_m1_m1_2_at_m3_m3_4, six_from_m1_m1_2_at_m3_m1_2, six_from_m1_m1_2_at_m3_m1_4, six_from_m1_m1_2_at_m1_m3_2, six_from_m1_m1_2_at_m1_m3_4, six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_m1_m1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 1, 0⟩ = ⟨0, 0, -v.r + v.z, -v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 1, 2⟩ = ⟨0, 0, 2 * v.x + 2 * v.y, -2 * v.r + 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 1, 0⟩ = ⟨v.r - v.z, v.x + v.y, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, 0, 1⟩ =
      ⟨-v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r - v.x + v.y + 2 * v.z, -2 * v.x + 6 * v.z, 2 * v.r - 6 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_m1_0, six_from_m1_m1_2_at_m3_m1_2, six_from_m1_m1_2_at_m3_1_0, six_from_m1_m1_2_at_m3_1_2, six_from_m1_m1_2_at_m1_m1_0, six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_m1_1_0, six_from_m1_m1_2_at_m1_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 1, 4⟩ = ⟨0, 0, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 1, 4⟩ = ⟨v.r - v.z, v.x + v.y, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_0_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, 0, 3⟩ =
      ⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r + 6 * v.y, -2 * v.x + 6 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_m1_2, six_from_m1_m1_2_at_m3_m1_4, six_from_m1_m1_2_at_m3_1_2, six_from_m1_m1_2_at_m3_1_4, six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_m1_1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_m3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -3, 0⟩ = ⟨v.r + v.z, v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_1_m3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -3, 2⟩ = ⟨-2 * v.x + 2 * v.y, 2 * v.r + 2 * v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -1, 0⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_m1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -1, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_m1_m1_2_at_0_m2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, -2, 1⟩ =
      ⟨-v.r + 5 * v.x - v.y - v.z, -5 * v.r - v.x + v.y - v.z, 3 * v.r - 2 * v.x + 3 * v.z, 2 * v.r + 3 * v.x - 3 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_m3_0, six_from_m1_m1_2_at_m1_m3_2, six_from_m1_m1_2_at_m1_m1_0, six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_1_m3_0, six_from_m1_m1_2_at_1_m3_2, six_from_m1_m1_2_at_1_m1_0, six_from_m1_m1_2_at_1_m1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_m3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -3, 4⟩ = ⟨-v.r - v.z, -v.x + v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_m1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -1, 4⟩ = ⟨-2 * v.x, 2 * v.r, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_m1_m1_2_at_0_m2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, -2, 3⟩ =
      ⟨5 * v.r + v.x - v.y + v.z, -v.r + 5 * v.x - v.y - v.z, -2 * v.r - 3 * v.x + 3 * v.y, 3 * v.r - 2 * v.x + 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_m3_2, six_from_m1_m1_2_at_m1_m3_4, six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_1_m3_2, six_from_m1_m1_2_at_1_m3_4, six_from_m1_m1_2_at_1_m1_2, six_from_m1_m1_2_at_1_m1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 1, 0⟩ = ⟨-v.r + v.z, -v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 1, 2⟩ = ⟨-2 * v.x - 2 * v.y, 2 * v.r - 2 * v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_m1_m1_2_at_0_0_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, 0, 1⟩ =
      ⟨4 * v.r + 2 * v.x - 4 * v.y - 6 * v.z, -2 * v.r + 4 * v.x + 6 * v.y - 4 * v.z, -3 * v.r - 2 * v.x + 3 * v.z, 2 * v.r - 3 * v.x - 3 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_m1_0, six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_m1_1_0, six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_1_m1_0, six_from_m1_m1_2_at_1_m1_2, six_from_m1_m1_2_at_1_1_0, six_from_m1_m1_2_at_1_1_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_1_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 1, 4⟩ = ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_0_0_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, 0, 3⟩ =
      ⟨-2 * v.r + 4 * v.x + 6 * v.y - 4 * v.z, -4 * v.r - 2 * v.x + 4 * v.y + 6 * v.z, 2 * v.r - 3 * v.x - 3 * v.y, 3 * v.r + 2 * v.x - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_m1_2, six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_1_m1_2, six_from_m1_m1_2_at_1_m1_4, six_from_m1_m1_2_at_1_1_2, six_from_m1_m1_2_at_1_1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_m1_m1_2_at_m1_m1_2 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v))
      ⟨-1, -1, 2⟩ =
      ⟨12 * v.r + 4 * v.x + 12 * v.z, -4 * v.r + 12 * v.x - 12 * v.y, -8 * v.r - 8 * v.x - 8 * v.y + 12 * v.z, 8 * v.r - 8 * v.x - 12 * v.y - 8 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_m1_m1_2_at_m2_m2_1, nine_from_m1_m1_2_at_m2_m2_3, nine_from_m1_m1_2_at_m2_0_1, nine_from_m1_m1_2_at_m2_0_3, nine_from_m1_m1_2_at_0_m2_1, nine_from_m1_m1_2_at_0_m2_3, nine_from_m1_m1_2_at_0_0_1, nine_from_m1_m1_2_at_0_0_3]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_m3_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -3, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m3_m1_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, -1, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_m3_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -3, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_m1_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, -1, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_m2_5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, -2, 5⟩ =
      ⟨-2 * v.r - v.x - v.y - 2 * v.z, v.r - 2 * v.x + 2 * v.y - v.z, -v.r - 3 * v.x - v.y - v.z, 3 * v.r - v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_m3_4, six_from_m1_m1_2_at_m3_m3_6, six_from_m1_m1_2_at_m3_m1_4, six_from_m1_m1_2_at_m3_m1_6, six_from_m1_m1_2_at_m1_m3_4, six_from_m1_m1_2_at_m1_m3_6, six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_m1_m1_6]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_1_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_1_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_0_5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, 0, 5⟩ =
      ⟨-v.r - 2 * v.x - 2 * v.y - v.z, 2 * v.r - v.x + v.y - 2 * v.z, -2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_m1_4, six_from_m1_m1_2_at_m3_m1_6, six_from_m1_m1_2_at_m3_1_4, six_from_m1_m1_2_at_m3_1_6, six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_m1_m1_6, six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_m1_1_6]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_m3_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -3, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_1_m1_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, -1, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_0_m2_5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, -2, 5⟩ =
      ⟨-v.r - 3 * v.x - v.y - v.z, 3 * v.r - v.x + v.y - v.z, -v.r - 2 * v.x - v.z, 2 * v.r - v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_m3_4, six_from_m1_m1_2_at_m1_m3_6, six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_m1_m1_6, six_from_m1_m1_2_at_1_m3_4, six_from_m1_m1_2_at_1_m3_6, six_from_m1_m1_2_at_1_m1_4, six_from_m1_m1_2_at_1_m1_6]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_1_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 1, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_0_0_5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, 0, 5⟩ =
      ⟨-2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y, v.r - 2 * v.x - v.z, 2 * v.r + v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_m1_4, six_from_m1_m1_2_at_m1_m1_6, six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_m1_1_6, six_from_m1_m1_2_at_1_m1_4, six_from_m1_m1_2_at_1_m1_6, six_from_m1_m1_2_at_1_1_4, six_from_m1_m1_2_at_1_1_6]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_m1_m1_2_at_m1_m1_4 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v))
      ⟨-1, -1, 4⟩ =
      ⟨-8 * v.r, -8 * v.x, 8 * v.r - 8 * v.y - 8 * v.z, 8 * v.x + 8 * v.y - 8 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_m1_m1_2_at_m2_m2_3, nine_from_m1_m1_2_at_m2_m2_5, nine_from_m1_m1_2_at_m2_0_3, nine_from_m1_m1_2_at_m2_0_5, nine_from_m1_m1_2_at_0_m2_3, nine_from_m1_m1_2_at_0_m2_5, nine_from_m1_m1_2_at_0_0_3, nine_from_m1_m1_2_at_0_0_5]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m3_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, 2, 1⟩ =
      ⟨-v.x - v.y, v.r - v.z, v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_1_0, six_from_m1_m1_2_at_m3_1_2, six_from_m1_m1_2_at_m3_3_0, six_from_m1_m1_2_at_m3_3_2, six_from_m1_m1_2_at_m1_1_0, six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_m1_3_0, six_from_m1_m1_2_at_m1_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, 2, 3⟩ =
      ⟨v.r - v.z, v.x + v.y, v.r + v.x + v.y - v.z, -v.r + v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_1_2, six_from_m1_m1_2_at_m3_1_4, six_from_m1_m1_2_at_m3_3_2, six_from_m1_m1_2_at_m3_3_4, six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_m1_3_2, six_from_m1_m1_2_at_m1_3_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 3, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_0_2_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, 2, 1⟩ =
      ⟨v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z, v.r - v.z, v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_1_0, six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_m1_3_0, six_from_m1_m1_2_at_m1_3_2, six_from_m1_m1_2_at_1_1_0, six_from_m1_m1_2_at_1_1_2, six_from_m1_m1_2_at_1_3_0, six_from_m1_m1_2_at_1_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_3_4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 3, 4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_0_2_3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, 2, 3⟩ =
      ⟨-v.r - v.x - v.y + v.z, v.r - v.x - v.y - v.z, -v.x - v.y, v.r - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_1_2, six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_m1_3_2, six_from_m1_m1_2_at_m1_3_4, six_from_m1_m1_2_at_1_1_2, six_from_m1_m1_2_at_1_1_4, six_from_m1_m1_2_at_1_3_2, six_from_m1_m1_2_at_1_3_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_m1_m1_2_at_m1_1_2 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v))
      ⟨-1, 1, 2⟩ =
      ⟨0, 0, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_m1_m1_2_at_m2_0_1, nine_from_m1_m1_2_at_m2_0_3, nine_from_m1_m1_2_at_m2_2_1, nine_from_m1_m1_2_at_m2_2_3, nine_from_m1_m1_2_at_0_0_1, nine_from_m1_m1_2_at_0_0_3, nine_from_m1_m1_2_at_0_2_1, nine_from_m1_m1_2_at_0_2_3]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_m3_3_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-3, 3, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_m1_m1_2_at_m1_3_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-1, 3, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_m2_2_5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨-2, 2, 5⟩ =
      ⟨-v.x - v.y, v.r - v.z, v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m3_1_4, six_from_m1_m1_2_at_m3_1_6, six_from_m1_m1_2_at_m3_3_4, six_from_m1_m1_2_at_m3_3_6, six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_m1_1_6, six_from_m1_m1_2_at_m1_3_4, six_from_m1_m1_2_at_m1_3_6]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_m1_m1_2_at_1_3_6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨-1, -1, 2⟩ v) ⟨1, 3, 6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_m1_m1_2_at_0_2_5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v) ⟨0, 2, 5⟩ =
      ⟨v.r - v.x - v.y - v.z, v.r + v.x + v.y - v.z, v.r - v.z, v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_m1_m1_2_at_m1_1_4, six_from_m1_m1_2_at_m1_1_6, six_from_m1_m1_2_at_m1_3_4, six_from_m1_m1_2_at_m1_3_6, six_from_m1_m1_2_at_1_1_4, six_from_m1_m1_2_at_1_1_6, six_from_m1_m1_2_at_1_3_4, six_from_m1_m1_2_at_1_3_6]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_m1_m1_2_at_m1_1_4 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v))
      ⟨-1, 1, 4⟩ =
      ⟨-4 * v.r + 4 * v.y - 4 * v.z, -4 * v.x + 4 * v.y + 4 * v.z, -4 * v.r + 8 * v.y, -4 * v.x + 8 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_m1_m1_2_at_m2_0_3, nine_from_m1_m1_2_at_m2_0_5, nine_from_m1_m1_2_at_m2_2_3, nine_from_m1_m1_2_at_m2_2_5, nine_from_m1_m1_2_at_0_0_3, nine_from_m1_m1_2_at_0_0_5, nine_from_m1_m1_2_at_0_2_3, nine_from_m1_m1_2_at_0_2_5]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem fifteen_from_m1_m1_2_at_0_0_3_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks
      (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v)))
      ⟨0, 0, 3⟩) =
      ⟨-8 * v.r + 16 * v.x + 24 * v.y + 32 * v.z, -16 * v.r - 8 * v.x - 32 * v.y + 24 * v.z, 0, 0⟩ := by
  generalize hψ : runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨-1, -1, 2⟩ v)) = ψ
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [← hψ, twelve_from_m1_m1_2_at_m1_m1_2, twelve_from_m1_m1_2_at_m1_m1_4, twelve_from_m1_m1_2_at_m1_1_2, twelve_from_m1_m1_2_at_m1_1_4]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring


/-! B. The words at the class places. -/

theorem repAAt_class_10 : repAAt ⟨1, 0, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨0, 1, -3⟩ true] ++ APFSib.Holonomy.nineTicks := by
  simp [repAAt, vadd]

theorem the_word_repA_acts_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (repAAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = repA10 *ᵥ cpart v := by
  rw [repAAt_class_10]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_0_0_at_0_1_m3, nine_from_0_1_m3_at_1_0_0]
  ext i
  fin_cases i <;> simp [cpart, repA10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repBAt_class_10 : repBAt ⟨1, 0, 0⟩ = APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨1, 2, -2⟩ false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks := by
  simp [repBAt, vadd]

theorem the_word_repB_acts_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (repBAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = repB10 *ᵥ cpart v := by
  rw [repBAt_class_10]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [twelve_from_1_0_0_at_1_2_m2_against, twelve_from_1_2_m2_at_1_0_0]
  ext i
  fin_cases i <;> simp [cpart, repB10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoSAAt_class_10 : undoSAAt ⟨1, 0, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨0, 1, -3⟩ true] ++ APFSib.Holonomy.nineTicks ++
    [.make ⟨1, 0, -4⟩ false] ++ APFSib.Holonomy.nineTicks ++ [.make ⟨0, 1, -3⟩ true] ++ APFSib.Holonomy.nineTicks := by
  simp [undoSAAt, vadd]

theorem the_word_undoSA_acts_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoSAAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = undoSA10 *ᵥ cpart v := by
  rw [undoSAAt_class_10]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_0_0_at_0_1_m3, nine_from_0_1_m3_at_1_0_m4, nine_from_1_0_m4_at_0_1_m3, nine_from_0_1_m3_at_1_0_0]
  ext i
  fin_cases i <;> simp [cpart, undoSA10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repAAt_class_01 : repAAt ⟨0, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨1, 0, -3⟩ false] ++ APFSib.Holonomy.nineTicks := by
  simp [repAAt, vadd]

theorem the_word_repA_acts_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (repAAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = repA01 *ᵥ cpart v := by
  rw [repAAt_class_01]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_0_1_0_at_1_0_m3, nine_from_1_0_m3_at_0_1_0]
  ext i
  fin_cases i <;> simp [cpart, repA01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repBAt_class_01 : repBAt ⟨0, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨0, -1, 2⟩ true] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks := by
  simp [repBAt, vadd]

theorem the_word_repB_acts_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (repBAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = repB01 *ᵥ cpart v := by
  rw [repBAt_class_01]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [twelve_from_0_1_0_at_0_m1_2_with, twelve_from_0_m1_2_at_0_1_0]
  ext i
  fin_cases i <;> simp [cpart, repB01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoSAAt_class_01 : undoSAAt ⟨0, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨1, 0, -3⟩ false] ++ APFSib.Holonomy.nineTicks ++
    [.make ⟨0, 1, -4⟩ true] ++ APFSib.Holonomy.nineTicks ++ [.make ⟨1, 0, -3⟩ false] ++ APFSib.Holonomy.nineTicks := by
  simp [undoSAAt, vadd]

theorem the_word_undoSA_acts_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoSAAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = undoSA01 *ᵥ cpart v := by
  rw [undoSAAt_class_01]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_0_1_0_at_1_0_m3, nine_from_1_0_m3_at_0_1_m4, nine_from_0_1_m4_at_1_0_m3, nine_from_1_0_m3_at_0_1_0]
  ext i
  fin_cases i <;> simp [cpart, undoSA01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repAAt_class_11 : repAAt ⟨1, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨0, 0, 3⟩ true] ++ APFSib.Holonomy.nineTicks := by
  simp [repAAt, vadd]

theorem the_word_repA_acts_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (repAAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = repA11 *ᵥ cpart v := by
  rw [repAAt_class_11]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_1_0_at_0_0_3, nine_from_0_0_3_at_1_1_0]
  ext i
  fin_cases i <;> simp [cpart, repA11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repBAt_class_11 : repBAt ⟨1, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨1, -1, -2⟩ false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks := by
  simp [repBAt, vadd]

theorem the_word_repB_acts_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (repBAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = repB11 *ᵥ cpart v := by
  rw [repBAt_class_11]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [twelve_from_1_1_0_at_1_m1_m2_against, twelve_from_1_m1_m2_at_1_1_0]
  ext i
  fin_cases i <;> simp [cpart, repB11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoSAAt_class_11 : undoSAAt ⟨1, 1, 0⟩ = APFSib.Holonomy.nineTicks ++ [.make ⟨0, 0, 3⟩ true] ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨-1, -1, 2⟩ false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨0, 0, 3⟩ true] ++ APFSib.Holonomy.nineTicks := by
  simp [undoSAAt, vadd]

theorem the_word_undoSA_acts_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (undoSAAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = undoSA11 *ᵥ cpart v := by
  rw [undoSAAt_class_11]
  simp only [APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]
  rw [nine_from_1_1_0_at_0_0_3, three_from_0_0_3_at_m1_m1_2, fifteen_from_m1_m1_2_at_0_0_3_with, nine_from_0_0_3_at_1_1_0]
  ext i
  fin_cases i <;> simp [cpart, undoSA11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repAAt_class_00 : repAAt ⟨0, 0, 0⟩ = APFOne.TiePlane.repFirstA := by
  simp [repAAt, vadd, APFOne.TiePlane.repFirstA]

theorem repBAt_class_00 : repBAt ⟨0, 0, 0⟩ = APFOne.TiePlane.repFirstB := by
  simp [repBAt, vadd, APFOne.TiePlane.repFirstB]

theorem undoSAAt_class_00 : undoSAAt ⟨0, 0, 0⟩ = APFOne.TiePlane.undoSecondA := by
  simp [undoSAAt, vadd, APFOne.TiePlane.undoSecondA]

theorem moveWord_repAAt (c a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    moveWord a (repAAt c) = repAAt (vadd c a) := by
  have hpx : (vadd c a).x % 2 = c.x % 2 := by simp only [vadd]; omega
  have hpy : (vadd c a).y % 2 = c.y % 2 := by simp only [vadd]; omega
  unfold repAAt
  rw [hpx, hpy]
  have e : ∀ q : V3, vadd (vadd c q) a = vadd (vadd c a) q := fun q => by ext <;> simp only [vadd] <;> ring
  split_ifs <;> simp [moveWord, moveStep, APFSib.Holonomy.nineTicks, e]

theorem moveWord_repBAt (c a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    moveWord a (repBAt c) = repBAt (vadd c a) := by
  have hpx : (vadd c a).x % 2 = c.x % 2 := by simp only [vadd]; omega
  have hpy : (vadd c a).y % 2 = c.y % 2 := by simp only [vadd]; omega
  unfold repBAt
  rw [hpx, hpy]
  have e : ∀ q : V3, vadd (vadd c q) a = vadd (vadd c a) q := fun q => by ext <;> simp only [vadd] <;> ring
  split_ifs <;> simp [moveWord, moveStep, APFSib.Holonomy.nineTicks, APFSib.Holonomy.threeTicks, e]

theorem moveWord_undoSAAt (c a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    moveWord a (undoSAAt c) = undoSAAt (vadd c a) := by
  have hpx : (vadd c a).x % 2 = c.x % 2 := by simp only [vadd]; omega
  have hpy : (vadd c a).y % 2 = c.y % 2 := by simp only [vadd]; omega
  unfold undoSAAt
  rw [hpx, hpy]
  have e : ∀ q : V3, vadd (vadd c q) a = vadd (vadd c a) q := fun q => by ext <;> simp only [vadd] <;> ring
  split_ifs <;> simp [moveWord, moveStep, APFSib.Holonomy.nineTicks, APFSib.Holonomy.threeTicks, e]

theorem the_word_repA_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (repAAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      repMatAAt p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
      show repMatAAt p = APFOne.TiePlane.repMatA by simp [repMatAAt, byClass, hx, hy], repAAt_class_00]
    exact APFOne.TiePlane.repFirstA_acts_at_the_origin_by_its_matrix v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show repMatAAt p = repA01 by simp [repMatAAt, byClass, hx, hy]]
    exact the_word_repA_acts_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show repMatAAt p = repA10 by simp [repMatAAt, byClass, hx, hy]]
    exact the_word_repA_acts_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show repMatAAt p = repA11 by simp [repMatAAt, byClass, hx, hy]]
    exact the_word_repA_acts_at_the_class_place_11 v

theorem at_every_place_the_word_repA_acts_by_its_matrix (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (repAAt p) (onlyAt p v) p) = repMatAAt p *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (repAAt (classOf p))
    (classOf p) a hx hy (repMatAAt p) (the_word_repA_at_a_places_class p) v
  rw [moveWord_repAAt _ _ hx hy, hp] at h
  exact h

theorem the_word_repB_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (repBAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      repMatBAt p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
      show repMatBAt p = APFOne.TiePlane.repMatB by simp [repMatBAt, byClass, hx, hy], repBAt_class_00]
    exact APFOne.TiePlane.repFirstB_acts_at_the_origin_by_its_matrix v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show repMatBAt p = repB01 by simp [repMatBAt, byClass, hx, hy]]
    exact the_word_repB_acts_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show repMatBAt p = repB10 by simp [repMatBAt, byClass, hx, hy]]
    exact the_word_repB_acts_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show repMatBAt p = repB11 by simp [repMatBAt, byClass, hx, hy]]
    exact the_word_repB_acts_at_the_class_place_11 v

theorem at_every_place_the_word_repB_acts_by_its_matrix (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (repBAt p) (onlyAt p v) p) = repMatBAt p *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (repBAt (classOf p))
    (classOf p) a hx hy (repMatBAt p) (the_word_repB_at_a_places_class p) v
  rw [moveWord_repBAt _ _ hx hy, hp] at h
  exact h

theorem the_word_undoSA_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (undoSAAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      undoMatSAAt p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
      show undoMatSAAt p = APFOne.TiePlane.undoMatSA by simp [undoMatSAAt, byClass, hx, hy], undoSAAt_class_00]
    exact APFOne.TiePlane.undoSecondA_acts_at_the_origin_by_its_matrix v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show undoMatSAAt p = undoSA01 by simp [undoMatSAAt, byClass, hx, hy]]
    exact the_word_undoSA_acts_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show undoMatSAAt p = undoSA10 by simp [undoMatSAAt, byClass, hx, hy]]
    exact the_word_undoSA_acts_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show undoMatSAAt p = undoSA11 by simp [undoMatSAAt, byClass, hx, hy]]
    exact the_word_undoSA_acts_at_the_class_place_11 v

theorem at_every_place_the_word_undoSA_acts_by_its_matrix (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (undoSAAt p) (onlyAt p v) p) = undoMatSAAt p *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (undoSAAt (classOf p))
    (classOf p) a hx hy (undoMatSAAt p) (the_word_undoSA_at_a_places_class p) v
  rw [moveWord_undoSAAt _ _ hx hy, hp] at h
  exact h

/-! C. Segments and the two words on the opposite corners at every place. -/

theorem an_exchanged_segment_at_a_place_on_opposite_corners (p : V3) (l : List OneStep) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ v : Num4, cpart (runThrough tubeFormLinks l (onlyAt p v) p) = M *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (swapSegmentAt p l J) (0, 1) = sixMat p 0 0 * M 1 1 * toC J (0, 1) + sixMat p 0 1 * M 1 0 * toC J (1, 0) ∧
      toC (swapSegmentAt p l J) (1, 0) = sixMat p 1 0 * M 0 1 * toC J (0, 1) + sixMat p 1 1 * M 0 0 * toC J (1, 0) ∧
      toC (swapSegmentAt p l J) (0, 0) = 0 ∧ toC (swapSegmentAt p l J) (1, 1) = 0 := by
  have hJ : toC (runSecond tubeFormLinks l (runFirst tubeFormLinks sixTickList
      (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p) = (secondM M * firstM (sixMat p)) *ᵥ toC J := by
    rw [both_ways_words_from_both_ways_at_a_place,
      APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks l (onlyAt p v) p) M hM,
      APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks sixTickList (onlyAt p v) p) (sixMat p)
        (fun v => at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p 2 v),
      Matrix.mulVec_mulVec]
  obtain ⟨h1, h2, h3, h4⟩ := APFOne.TieLoop.the_pair_making_on_opposite_sides_keeps_two_corners
    (runSecond tubeFormLinks l (runFirst tubeFormLinks sixTickList (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p)
  refine ⟨?_, ?_, h3, h4⟩
  · rw [swapSegmentAt, h1, hJ, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]; ring
  · rw [swapSegmentAt, h2, hJ, APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]; ring

theorem at_every_place_the_plane_repeat_on_opposite_corners (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (planeRepeatAt p J) (0, 1) = planeRepMatAt p 0 0 * toC J (0, 1) ∧
      toC (planeRepeatAt p J) (1, 0) = planeRepMatAt p 1 1 * toC J (1, 0) ∧
      toC (planeRepeatAt p J) (0, 0) = 0 ∧ toC (planeRepeatAt p J) (1, 1) = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := APFOne.TieUndoEvery.a_segment_at_a_place_on_opposite_corners p (repAAt p) (repMatAAt p)
    (at_every_place_the_word_repA_acts_by_its_matrix p) J h00 h11
  obtain ⟨b1, b2, b3, b4⟩ := APFOne.TieUndoEvery.a_segment_at_a_place_on_opposite_corners p (repBAt p) (repMatBAt p)
    (at_every_place_the_word_repB_acts_by_its_matrix p) (APFOne.TieUndoEvery.tieSegmentAt p (repAAt p) J) a3 a4
  unfold planeRepeatAt
  refine ⟨?_, ?_, b3, b4⟩ <;> simp only [b1, b2, a1, a2] <;>
    rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [repMatAAt, repMatBAt, planeRepMatAt, sixMat, byClass, hx, hy] <;> norm_num <;>
    simp [F00, F01, F10, F11, repA10, repA01, repA11, repB10, repB01, repB11, APFOne.TiePlane.repMatA, APFOne.TiePlane.repMatB, APFOne.TiePlane.planeRepMat] <;> apply Complex.ext <;> simp <;> ring

theorem at_every_place_the_plane_undo_on_opposite_corners (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (planeUndoAt p J) (0, 1) = planeUndoMatAt p 0 0 * toC J (0, 1) ∧
      toC (planeUndoAt p J) (1, 0) = planeUndoMatAt p 1 1 * toC J (1, 0) ∧
      toC (planeUndoAt p J) (0, 0) = 0 ∧ toC (planeUndoAt p J) (1, 1) = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := an_exchanged_segment_at_a_place_on_opposite_corners p (undoSAAt p) (undoMatSAAt p)
    (at_every_place_the_word_undoSA_acts_by_its_matrix p) J h00 h11
  obtain ⟨b1, b2, b3, b4⟩ := an_exchanged_segment_at_a_place_on_opposite_corners p (repBAt p) (repMatBAt p)
    (at_every_place_the_word_repB_acts_by_its_matrix p) (swapSegmentAt p (undoSAAt p) J) a3 a4
  unfold planeUndoAt
  refine ⟨?_, ?_, b3, b4⟩ <;> simp only [b1, b2, a1, a2] <;>
    rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [undoMatSAAt, repMatBAt, planeUndoMatAt, sixMat, byClass, hx, hy] <;> norm_num <;>
    simp [F00, F01, F10, F11, repB10, repB01, repB11, undoSA10, undoSA01, undoSA11, APFOne.TiePlane.repMatB, APFOne.TiePlane.undoMatSA, APFOne.TiePlane.planeUndoMat] <;> apply Complex.ext <;> simp <;> ring

theorem at_every_place_the_undo_after_the_plane_repeat (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (planeUndoAt p (planeRepeatAt p J)) (0, 1) = planeFactorAt p * toC J (0, 1) ∧
      toC (planeUndoAt p (planeRepeatAt p J)) (1, 0) = planeFactorAt p * toC J (1, 0) ∧
      toC (planeUndoAt p (planeRepeatAt p J)) (0, 0) = 0 ∧ toC (planeUndoAt p (planeRepeatAt p J)) (1, 1) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := at_every_place_the_plane_repeat_on_opposite_corners p J h00 h11
  obtain ⟨u1, u2, u3, u4⟩ := at_every_place_the_plane_undo_on_opposite_corners p (planeRepeatAt p J) k3 k4
  refine ⟨?_, ?_, u3, u4⟩ <;> simp only [u1, u2, k1, k2] <;>
    rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [planeUndoMatAt, planeRepMatAt, planeFactorAt, byClass, hx, hy] <;> norm_num <;>
    (try simp [APFOne.TiePlane.planeRepMat, APFOne.TiePlane.planeUndoMat]) <;> apply Complex.ext <;> simp <;> ring

theorem at_every_place_the_plane_repeat_after_the_undo (p : V3) (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (planeRepeatAt p (planeUndoAt p J)) (0, 1) = planeFactorAt p * toC J (0, 1) ∧
      toC (planeRepeatAt p (planeUndoAt p J)) (1, 0) = planeFactorAt p * toC J (1, 0) ∧
      toC (planeRepeatAt p (planeUndoAt p J)) (0, 0) = 0 ∧ toC (planeRepeatAt p (planeUndoAt p J)) (1, 1) = 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := at_every_place_the_plane_undo_on_opposite_corners p J h00 h11
  obtain ⟨k1, k2, k3, k4⟩ := at_every_place_the_plane_repeat_on_opposite_corners p (planeUndoAt p J) u3 u4
  refine ⟨?_, ?_, k3, k4⟩ <;> simp only [k1, k2, u1, u2] <;>
    rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [planeUndoMatAt, planeRepMatAt, planeFactorAt, byClass, hx, hy] <;> norm_num <;>
    (try simp [APFOne.TiePlane.planeRepMat, APFOne.TiePlane.planeUndoMat]) <;> apply Complex.ext <;> simp <;> ring

/-! D. The maps of the opposite corners. -/

theorem at_every_place_the_plane_repeat_is_a_ledger_similitude (p : V3) :
    (planeRepMatAt p)ᴴ * planeRepMatAt p = (6553600 : ℂ) • 1 := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [planeRepMatAt, byClass, hx, hy] <;> norm_num <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [APFOne.TiePlane.planeRepMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    apply Complex.ext <;> simp <;> ring

theorem at_every_place_the_plane_undo_is_a_positive_multiple_of_the_repeats_adjoint (p : V3) :
    planeUndoMatAt p = undoScaleAt p • (planeRepMatAt p)ᴴ := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [planeUndoMatAt, planeRepMatAt, undoScaleAt, byClass, hx, hy] <;> norm_num <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [APFOne.TiePlane.planeRepMat, APFOne.TiePlane.planeUndoMat, conjTranspose_apply] <;>
    apply Complex.ext <;> simp <;> ring

theorem at_every_place_the_two_plane_maps_multiply_to_the_factor_in_either_order (p : V3) :
    planeUndoMatAt p * planeRepMatAt p = planeFactorAt p • 1 ∧
      planeRepMatAt p * planeUndoMatAt p = planeFactorAt p • 1 := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp only [planeUndoMatAt, planeRepMatAt, planeFactorAt, byClass, hx, hy] <;> norm_num <;>
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [APFOne.TiePlane.planeRepMat, APFOne.TiePlane.planeUndoMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

theorem the_scale_is_forty_or_five_and_the_factor_is_it_times_2560_squared (p : V3) :
    (undoScaleAt p = 40 ∨ undoScaleAt p = 5) ∧ planeFactorAt p = undoScaleAt p * 6553600 := by
  unfold undoScaleAt planeFactorAt byClass
  split_ifs <;> norm_num

theorem three_minus_four_i_to_a_power_is_not_five_to_it (n : ℕ) (hn : 0 < n) :
    (3 - 4 * I) ^ n ≠ (5 : ℂ) ^ n := by
  intro h
  have h' := congrArg (starRingEnd ℂ) h
  rw [map_pow, map_pow] at h'
  have e1 : (starRingEnd ℂ) (3 - 4 * I) = 3 + 4 * I := by
    apply Complex.ext <;> simp
  have e2 : (starRingEnd ℂ) (5 : ℂ) = 5 := by
    apply Complex.ext <;> simp
  rw [e1, e2] at h'
  exact APFOne.TiePlane.three_plus_four_i_to_a_power_is_not_five_to_it n hn h'

theorem at_every_place_the_corners_numbers_differ_in_every_power (p : V3) (n : ℕ) (hn : 0 < n) :
    (planeRepMatAt p 0 0) ^ n ≠ (planeRepMatAt p 1 1) ^ n := by
  have hc : (512 * I) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h34 := APFOne.TiePlane.three_plus_four_i_to_a_power_is_not_five_to_it n hn
  have h34' := three_minus_four_i_to_a_power_is_not_five_to_it n hn
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · simp only [planeRepMatAt, byClass, hx, hy]; norm_num
    exact APFOne.TiePlane.the_corners_numbers_differ_in_every_power n hn
  · simp only [planeRepMatAt, byClass, hx, hy]; norm_num
    rw [show (2048 + 1536 * I : ℂ) = (512 * I) * (3 - 4 * I) by apply Complex.ext <;> simp <;> ring,
      show (2560 * I : ℂ) = (512 * I) * 5 by ring]
    intro h
    rw [mul_pow (512 * I) (3 - 4 * I), mul_pow (512 * I) 5] at h
    exact h34' (mul_left_cancel₀ hc h)
  · simp only [planeRepMatAt, byClass, hx, hy]; norm_num
    rw [show (2048 + 1536 * I : ℂ) = (512 * I) * (3 - 4 * I) by apply Complex.ext <;> simp <;> ring,
      show (2560 * I : ℂ) = (512 * I) * 5 by ring]
    intro h
    rw [mul_pow (512 * I) 5, mul_pow (512 * I) (3 - 4 * I)] at h
    exact h34' (mul_left_cancel₀ hc h).symm
  · simp only [planeRepMatAt, byClass, hx, hy]; norm_num
    rw [show (-2048 + 1536 * I : ℂ) = (512 * I) * (3 + 4 * I) by apply Complex.ext <;> simp <;> ring,
      show (2560 * I : ℂ) = (512 * I) * 5 by ring]
    intro h
    rw [mul_pow (512 * I) 5, mul_pow (512 * I) (3 + 4 * I)] at h
    exact h34 (mul_left_cancel₀ hc h).symm

/-! E. The theorem of the file. -/

theorem at_every_place_the_tie_is_a_ledger_similitude_on_the_whole_two_corner_plane_and_an_undoing_word_is_a_positive_multiple_of_its_adjoint
    (p : V3) :
    (∀ v : Num4, cpart (runThrough tubeFormLinks (repAAt p) (onlyAt p v) p) = repMatAAt p *ᵥ cpart v) ∧
    (∀ v : Num4, cpart (runThrough tubeFormLinks (repBAt p) (onlyAt p v) p) = repMatBAt p *ᵥ cpart v) ∧
    (∀ v : Num4, cpart (runThrough tubeFormLinks (undoSAAt p) (onlyAt p v) p) = undoMatSAAt p *ᵥ cpart v) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (planeRepeatAt p J) (0, 1) = planeRepMatAt p 0 0 * toC J (0, 1) ∧
      toC (planeRepeatAt p J) (1, 0) = planeRepMatAt p 1 1 * toC J (1, 0) ∧
      toC (planeRepeatAt p J) (0, 0) = 0 ∧ toC (planeRepeatAt p J) (1, 1) = 0) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (planeUndoAt p J) (0, 1) = planeUndoMatAt p 0 0 * toC J (0, 1) ∧
      toC (planeUndoAt p J) (1, 0) = planeUndoMatAt p 1 1 * toC J (1, 0) ∧
      toC (planeUndoAt p J) (0, 0) = 0 ∧ toC (planeUndoAt p J) (1, 1) = 0) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (planeUndoAt p (planeRepeatAt p J)) (0, 1) = planeFactorAt p * toC J (0, 1) ∧
      toC (planeUndoAt p (planeRepeatAt p J)) (1, 0) = planeFactorAt p * toC J (1, 0) ∧
      toC (planeRepeatAt p (planeUndoAt p J)) (0, 1) = planeFactorAt p * toC J (0, 1) ∧
      toC (planeRepeatAt p (planeUndoAt p J)) (1, 0) = planeFactorAt p * toC J (1, 0)) ∧
    (planeRepMatAt p)ᴴ * planeRepMatAt p = (6553600 : ℂ) • 1 ∧
    planeUndoMatAt p = undoScaleAt p • (planeRepMatAt p)ᴴ ∧
    (planeUndoMatAt p * planeRepMatAt p = planeFactorAt p • 1 ∧ planeRepMatAt p * planeUndoMatAt p = planeFactorAt p • 1) ∧
    ((undoScaleAt p = 40 ∨ undoScaleAt p = 5) ∧ planeFactorAt p = undoScaleAt p * 6553600) ∧
    (∀ n : ℕ, 0 < n → (planeRepMatAt p 0 0) ^ n ≠ (planeRepMatAt p 1 1) ^ n) :=
  ⟨at_every_place_the_word_repA_acts_by_its_matrix p, at_every_place_the_word_repB_acts_by_its_matrix p,
    at_every_place_the_word_undoSA_acts_by_its_matrix p,
    fun J h00 h11 => at_every_place_the_plane_repeat_on_opposite_corners p J h00 h11,
    fun J h00 h11 => at_every_place_the_plane_undo_on_opposite_corners p J h00 h11,
    fun J h00 h11 => ⟨(at_every_place_the_undo_after_the_plane_repeat p J h00 h11).1,
      (at_every_place_the_undo_after_the_plane_repeat p J h00 h11).2.1,
      (at_every_place_the_plane_repeat_after_the_undo p J h00 h11).1,
      (at_every_place_the_plane_repeat_after_the_undo p J h00 h11).2.1⟩,
    at_every_place_the_plane_repeat_is_a_ledger_similitude p,
    at_every_place_the_plane_undo_is_a_positive_multiple_of_the_repeats_adjoint p,
    at_every_place_the_two_plane_maps_multiply_to_the_factor_in_either_order p,
    the_scale_is_forty_or_five_and_the_factor_is_it_times_2560_squared p,
    at_every_place_the_corners_numbers_differ_in_every_power p⟩

end APFOne.TiePlaneEvery
