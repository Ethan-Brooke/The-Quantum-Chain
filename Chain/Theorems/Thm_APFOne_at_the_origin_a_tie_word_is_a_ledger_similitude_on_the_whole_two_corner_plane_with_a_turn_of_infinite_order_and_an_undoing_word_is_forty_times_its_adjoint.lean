/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_the_origin_a_tie_word_is_a_ledger_similitude_on_the_whole_two_corner_plane_with_a_turn_of_infinite_order_and_an_undoing_word_is_forty_times_its_adjoint
title: At the origin under the tube form, a tie word of two segments is a ledger similitude on the whole two-corner plane, with RᴴR = 2560² and a turn of (3 + 4i)/5 between the corners, of infinite order; and an undoing word of two segments, the ways exchanged and one closed word inserted, acts there by forty times the repeat's adjoint, so the two undo each other in either order up to 262144000
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 22:06 Pacific: "Amendment E taken as agreed by both seats (Sib's
 refile of 22:01). Proceed: Sib on E-S1, the builder on typing E-B1 at the origin and then at every place by class".
 Amendment E, item E-B1. This seat's notes of 21:40 and 21:57 and their scripts (the words found by search and
 checked by the full joint simulation), and this pass's generator (the reads below, computed outside Lean and
 checked here). Pass 260's segment and its corner lemma, and the general lemmas of passes 251 and 253, used as they
 stand. Sib's note in Amendment E on the ways exchanged.
status: Theorems about the SUPPLIED world of record under the tube form, at the origin only. Nothing is derived
 from the inputs. Every other place is not typed here.
statement: in words.
 1. The reads: what three, nine, twelve and fifteen ticks of one way carry from one place to another under the tube
    form, at the places the words pass through, each as four whole-number forms.
 2. repFirstA, repFirstB and undoSecondA act at the origin by repMatA, repMatB and undoMatSA.
 3. A segment with the ways exchanged acts on the joint held at the origin by the second way's matrix after six
    ticks of the first way. On a joint held on the opposite corners it leaves the opposite corners only.
 4. On every joint held on the opposite corners, the repeat multiplies the corner (0, 1) by -2048 + 1536i and the
    corner (1, 0) by 2560i; the undoing word multiplies them by -81920 - 61440i and -102400i.
 5. So the undoing word after the repeat, and the repeat after the undoing word, each leave 262144000 times the
    joint.
 6. As maps of the two opposite corners: the repeat's adjoint times the repeat is 2560² times the identity, so the
    repeat is a ledger similitude on the whole plane; the undoing word's map is forty times the repeat's adjoint;
    the two multiply to 262144000 in either order.
 7. The corners' numbers differ in every power: (-2048 + 1536i)^n is not (2560i)^n for any n at least one, so the
    turn (3 + 4i)/5 between the corners is of infinite order.
 8. The theorem of the file joins 2 to 7.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. The undoing is up to the positive scale
 forty times 2560², as call 37 reads clause 15. Row 85's branch-line reading stands until a restatement takes the
 plane. Nothing here says a weight, a state, a share or a ratio is a probability. Nothing here is a gauge group or a
 field.
-/
import Definitions.Def_APFOne_TheTieOnTheWholeTwoCornerPlaneAtTheOriginATwoSegmentRepeatItsUndoingWordWithTheWaysExchangedAndAClosedWordAndTheirMatrices
import Theorems.Thm_APFOne_through_the_tie_at_the_origin_an_undoing_word_of_two_segments_undoes_the_repeat_up_to_minus_10240_in_either_order_so_clause_14_reaches_the_tie_there

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TiePlane

/-! A. The reads. -/

theorem iPow_neg_three_eq (q : Num4) : iPow (-3) q = iPow 1 q := by
  rw [show (-3 : ZMod 4) = 1 by decide]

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

theorem six_from_0_0_0_at_2_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 2, -2⟩ = ⟨-v.r + v.z, -v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_0_0_at_1_1_m3 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v)
      ⟨1, 1, -3⟩) = ⟨0, 0, 2 * v.r - v.x + v.y - 2 * v.z, v.r + 2 * v.x + 2 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_2_0_m4, six_from_0_0_0_at_2_0_m2, six_from_0_0_0_at_2_2_m4, six_from_0_0_0_at_2_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_1_1_m3_at_m1_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨-1, -1, -1⟩ = ⟨0, 0, v.r + v.z, v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_m3_at_m1_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨-1, -1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_m3_at_m1_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨-1, 1, -1⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_m3_at_m1_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨-1, 1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_m3_at_1_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨1, -1, -1⟩ = ⟨v.r + v.z, v.x - v.y, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_1_1_m3_at_1_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨1, -1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_1_1_m3_at_1_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨1, 1, -1⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, -2 * v.x, 2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_1_1_m3_at_1_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, -3⟩ v) ⟨1, 1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_1_1_m3_at_0_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, -3⟩ v) ⟨0, 0, 0⟩ =
      ⟨v.r - 2 * v.x + 2 * v.y - v.z, 2 * v.r + v.x + v.y + 2 * v.z, 3 * v.r - v.x + v.y - v.z, v.r + 3 * v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_1_1_m3_at_m1_m1_m1, six_from_1_1_m3_at_m1_m1_1, six_from_1_1_m3_at_m1_1_m1, six_from_1_1_m3_at_m1_1_1, six_from_1_1_m3_at_1_m1_m1, six_from_1_1_m3_at_1_m1_1, six_from_1_1_m3_at_1_1_m1, six_from_1_1_m3_at_1_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_m2_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_m2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, -2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_m2_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_m2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 2, -2⟩ = ⟨0, 0, v.x + v.y, -v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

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

theorem six_from_0_0_0_at_0_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 2, -2⟩ = ⟨-v.x - v.y, v.r - v.z, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_0_0_0_at_m1_1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨-1, 1, -3⟩ =
      ⟨-v.r - 2 * v.y + v.z, -v.x - v.y - 2 * v.z, -v.r + v.x - 3 * v.y + v.z, -v.r - v.x - v.y - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_m2_0_m4, six_from_0_0_0_at_m2_0_m2, six_from_0_0_0_at_m2_2_m4, six_from_0_0_0_at_m2_2_m2, six_from_0_0_0_at_0_0_m4, six_from_0_0_0_at_0_0_m2, six_from_0_0_0_at_0_2_m4, six_from_0_0_0_at_0_2_m2]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_m2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_0_0_at_m2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 2, 0⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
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

theorem six_from_0_0_0_at_0_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_0_0_at_m1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨-1, 1, -1⟩ =
      ⟨3 * v.x + 3 * v.y - 2 * v.z, -3 * v.r + 2 * v.y + 3 * v.z, -v.r - v.x - v.y + 5 * v.z, v.r - v.x - 5 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_m2_0_m2, six_from_0_0_0_at_m2_0_0, six_from_0_0_0_at_m2_2_m2, six_from_0_0_0_at_m2_2_0, six_from_0_0_0_at_0_0_m2, six_from_0_0_0_at_0_0_0, six_from_0_0_0_at_0_2_m2, six_from_0_0_0_at_0_2_0]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_m2_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_m2_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 4, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 4, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_0_0_at_m1_3_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨-1, 3, -3⟩ =
      ⟨v.r - v.z, v.x + v.y, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_m2_2_m4, six_from_0_0_0_at_m2_2_m2, six_from_0_0_0_at_m2_4_m4, six_from_0_0_0_at_m2_4_m2, six_from_0_0_0_at_0_2_m4, six_from_0_0_0_at_0_2_m2, six_from_0_0_0_at_0_4_m4, six_from_0_0_0_at_0_4_m2]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_m2_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_0_at_0_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_0_0_at_m1_3_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨-1, 3, -1⟩ =
      ⟨-v.x - v.y, v.r - v.z, -2 * v.x - 2 * v.y, 2 * v.r - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_m2_2_m2, six_from_0_0_0_at_m2_2_0, six_from_0_0_0_at_m2_4_m2, six_from_0_0_0_at_m2_4_0, six_from_0_0_0_at_0_2_m2, six_from_0_0_0_at_0_2_0, six_from_0_0_0_at_0_4_m2, six_from_0_0_0_at_0_4_0]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_0_0_0_at_0_2_m2_with (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v))
      ⟨0, 2, -2⟩) =
      ⟨8 * v.r - 4 * v.y - 8 * v.z, 8 * v.x + 8 * v.y - 4 * v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_0_0_at_m1_1_m3, nine_from_0_0_0_at_m1_1_m1, nine_from_0_0_0_at_m1_3_m3, nine_from_0_0_0_at_m1_3_m1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_m2_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_m2_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_m2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, 0, -2⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_m2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, 0, 0⟩ = ⟨0, 0, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_2_m2_at_0_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_0_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_0_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, 0, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, 0, 0⟩ = ⟨-v.x + v.y, v.r + v.z, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_2_m2_at_m1_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨-1, -1, -1⟩ =
      ⟨-v.r - v.z, -v.x + v.y, -v.r + v.x - v.y - v.z, -v.r - v.x + v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_m2_m2_m2, six_from_0_2_m2_at_m2_m2_0, six_from_0_2_m2_at_m2_0_m2, six_from_0_2_m2_at_m2_0_0, six_from_0_2_m2_at_0_m2_m2, six_from_0_2_m2_at_0_m2_0, six_from_0_2_m2_at_0_0_m2, six_from_0_2_m2_at_0_0_0]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_m2_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_m2_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_0_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_0_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m2_at_m1_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨-1, -1, 1⟩ =
      ⟨-v.x + v.y, v.r + v.z, -v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_m2_m2_0, six_from_0_2_m2_at_m2_m2_2, six_from_0_2_m2_at_m2_0_0, six_from_0_2_m2_at_m2_0_2, six_from_0_2_m2_at_0_m2_0, six_from_0_2_m2_at_0_m2_2, six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_0_0_2]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_m2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_2_m2_at_m2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, 2, 0⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_0_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, 2, -2⟩ = ⟨4 * v.x, -4 * v.r, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z, 2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_0_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, 2, 0⟩ = ⟨-2 * v.z, 2 * v.y, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_2_m2_at_m1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨-1, 1, -1⟩ =
      ⟨-3 * v.r + 2 * v.y - 3 * v.z, -3 * v.x + 3 * v.y + 2 * v.z, 6 * v.r - 4 * v.x - 2 * v.y + 4 * v.z, 4 * v.r + 6 * v.x - 4 * v.y - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_m2_0_m2, six_from_0_2_m2_at_m2_0_0, six_from_0_2_m2_at_m2_2_m2, six_from_0_2_m2_at_m2_2_0, six_from_0_2_m2_at_0_0_m2, six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_0_2_m2, six_from_0_2_m2_at_0_2_0]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_m2_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨-2, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_0_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨0, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m2_at_m1_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨-1, 1, 1⟩ =
      ⟨-v.x + v.y - 2 * v.z, v.r + 2 * v.y + v.z, -2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_m2_0_0, six_from_0_2_m2_at_m2_0_2, six_from_0_2_m2_at_m2_2_0, six_from_0_2_m2_at_m2_2_2, six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_0_0_2, six_from_0_2_m2_at_0_2_0, six_from_0_2_m2_at_0_2_2]
  simp only [ iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_2_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_2_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, 0, -2⟩ = ⟨2 * v.r + 2 * v.z, 2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, 0, 0⟩ = ⟨-v.x + v.y, v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_0_2_m2_at_1_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨1, -1, -1⟩ =
      ⟨v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z, -v.x + v.y, v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_0_m2_m2, six_from_0_2_m2_at_0_m2_0, six_from_0_2_m2_at_0_0_m2, six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_2_m2_m2, six_from_0_2_m2_at_2_m2_0, six_from_0_2_m2_at_2_0_m2, six_from_0_2_m2_at_2_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_2_m2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, -2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_2_m2_at_2_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, 0, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m2_at_1_m1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨1, -1, 1⟩ =
      ⟨-v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_0_m2_0, six_from_0_2_m2_at_0_m2_2, six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_0_0_2, six_from_0_2_m2_at_2_m2_0, six_from_0_2_m2_at_2_m2_2, six_from_0_2_m2_at_2_0_0, six_from_0_2_m2_at_2_0_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, 2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_0_2_m2_at_2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, 2, 0⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_0_2_m2_at_1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨1, 1, -1⟩ =
      ⟨6 * v.r - 2 * v.y, 6 * v.x - 2 * v.z, -v.r - 2 * v.x + 2 * v.y + v.z, 2 * v.r - v.x - v.y + 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_0_0_m2, six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_0_2_m2, six_from_0_2_m2_at_0_2_0, six_from_0_2_m2_at_2_0_m2, six_from_0_2_m2_at_2_0_0, six_from_0_2_m2_at_2_2_m2, six_from_0_2_m2_at_2_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_2_m2_at_2_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 2, -2⟩ v) ⟨2, 2, 2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_0_2_m2_at_1_1_1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v) ⟨1, 1, 1⟩ =
      ⟨-2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y, -2 * v.r - v.x - v.y - 2 * v.z, v.r - 2 * v.x + 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_2_m2_at_0_0_0, six_from_0_2_m2_at_0_0_2, six_from_0_2_m2_at_0_2_0, six_from_0_2_m2_at_0_2_2, six_from_0_2_m2_at_2_0_0, six_from_0_2_m2_at_2_0_2, six_from_0_2_m2_at_2_2_0, six_from_0_2_m2_at_2_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_0_2_m2_at_0_0_0 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 2, -2⟩ v))
      ⟨0, 0, 0⟩ =
      ⟨8 * v.r - 4 * v.y, 8 * v.x - 4 * v.z, 4 * v.r - 4 * v.x - 4 * v.y, 4 * v.r + 4 * v.x - 4 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_0_2_m2_at_m1_m1_m1, nine_from_0_2_m2_at_m1_m1_1, nine_from_0_2_m2_at_m1_1_m1, nine_from_0_2_m2_at_m1_1_1, nine_from_0_2_m2_at_1_m1_m1, nine_from_0_2_m2_at_1_m1_1, nine_from_0_2_m2_at_1_1_m1, nine_from_0_2_m2_at_1_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem three_from_1_1_m3_at_2_2_m4 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨1, 1, -3⟩ v)
      ⟨2, 2, -4⟩) = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp; ring

theorem six_from_2_2_m4_at_0_m2_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, -2, -6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_0_m2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, -2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_0_0_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 0, -6⟩ = ⟨0, 0, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 0, -4⟩ = ⟨0, 0, -2 * v.x + 2 * v.y, 2 * v.r + 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_2_m2_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, -2, -6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_m2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, -2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_0_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 0, -6⟩ = ⟨v.r + v.z, v.x - v.y, v.r + v.z, v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 0, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_1_m1_m5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, -1, -5⟩ =
      ⟨v.r + v.z, v.x - v.y, v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_m2_m6, six_from_2_2_m4_at_0_m2_m4, six_from_2_2_m4_at_0_0_m6, six_from_2_2_m4_at_0_0_m4, six_from_2_2_m4_at_2_m2_m6, six_from_2_2_m4_at_2_m2_m4, six_from_2_2_m4_at_2_0_m6, six_from_2_2_m4_at_2_0_m4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_0_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 0, -2⟩ = ⟨0, 0, v.r + v.z, v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 0, -2⟩ = ⟨v.r + v.z, v.x - v.y, v.r + v.z, v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_1_m1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, -1, -3⟩ =
      ⟨-v.x + v.y, v.r + v.z, -v.r - v.x + v.y - v.z, v.r - v.x + v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_m2_m4, six_from_2_2_m4_at_0_m2_m2, six_from_2_2_m4_at_0_0_m4, six_from_2_2_m4_at_0_0_m2, six_from_2_2_m4_at_2_m2_m4, six_from_2_2_m4_at_2_m2_m2, six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_2_0_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_2_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 2, -6⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_2_2_m4_at_2_2_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 2, -6⟩ = ⟨2 * v.z, -2 * v.y, -v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_2_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 2, -4⟩ = ⟨4 * v.x, -4 * v.r, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z, 2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_2_m4_at_1_1_m5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, 1, -5⟩ =
      ⟨3 * v.x - 3 * v.y - 2 * v.z, -3 * v.r + 2 * v.y - 3 * v.z, -4 * v.r - 6 * v.x + 4 * v.y + 2 * v.z, 6 * v.r - 4 * v.x - 2 * v.y + 4 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_0_m6, six_from_2_2_m4_at_0_0_m4, six_from_2_2_m4_at_0_2_m6, six_from_2_2_m4_at_0_2_m4, six_from_2_2_m4_at_2_0_m6, six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_2_2_m6, six_from_2_2_m4_at_2_2_m4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 2, -2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 2, -2⟩ = ⟨-2 * v.z, 2 * v.y, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_2_m4_at_1_1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, 1, -3⟩ =
      ⟨-3 * v.r + 2 * v.y - 3 * v.z, -3 * v.x + 3 * v.y + 2 * v.z, 6 * v.r - 4 * v.x - 2 * v.y + 4 * v.z, 4 * v.r + 6 * v.x - 4 * v.y - 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_0_m4, six_from_2_2_m4_at_0_0_m2, six_from_2_2_m4_at_0_2_m4, six_from_2_2_m4_at_0_2_m2, six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_2_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_m2_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, -2, -6⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_4_m2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, -2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_4_0_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 0, -6⟩ = ⟨-v.r - v.z, -v.x + v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_0_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 0, -4⟩ = ⟨2 * v.x - 2 * v.y, -2 * v.r - 2 * v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_2_m4_at_3_m1_m5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, -1, -5⟩ =
      ⟨v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z, -v.x + v.y, v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_m2_m6, six_from_2_2_m4_at_2_m2_m4, six_from_2_2_m4_at_2_0_m6, six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_4_m2_m6, six_from_2_2_m4_at_4_m2_m4, six_from_2_2_m4_at_4_0_m6, six_from_2_2_m4_at_4_0_m4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, -2, -2⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_4_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 0, -2⟩ = ⟨v.r + v.z, v.x - v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_3_m1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, -1, -3⟩ =
      ⟨v.r + v.x - v.y + v.z, -v.r + v.x - v.y - v.z, v.r + v.z, v.x - v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_m2_m4, six_from_2_2_m4_at_2_m2_m2, six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_4_m2_m4, six_from_2_2_m4_at_4_m2_m2, six_from_2_2_m4_at_4_0_m4, six_from_2_2_m4_at_4_0_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_2_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 2, -6⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_2_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 2, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_2_2_m4_at_3_1_m5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, 1, -5⟩ =
      ⟨6 * v.x - 2 * v.z, -6 * v.r + 2 * v.y, 2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_0_m6, six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_2_2_m6, six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_4_0_m6, six_from_2_2_m4_at_4_0_m4, six_from_2_2_m4_at_4_2_m6, six_from_2_2_m4_at_4_2_m4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 2, -2⟩ = ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_2_m4_at_3_1_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, 1, -3⟩ =
      ⟨6 * v.r - 2 * v.y, 6 * v.x - 2 * v.z, -v.r - 2 * v.x + 2 * v.y + v.z, 2 * v.r - v.x - v.y + 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_0_m4, six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_4_0_m4, six_from_2_2_m4_at_4_0_m2, six_from_2_2_m4_at_4_2_m4, six_from_2_2_m4_at_4_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_2_2_m4_at_2_0_m4 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v))
      ⟨2, 0, -4⟩ =
      ⟨0, 0, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_2_2_m4_at_1_m1_m5, nine_from_2_2_m4_at_1_m1_m3, nine_from_2_2_m4_at_1_1_m5, nine_from_2_2_m4_at_1_1_m3, nine_from_2_2_m4_at_3_m1_m5, nine_from_2_2_m4_at_3_m1_m3, nine_from_2_2_m4_at_3_1_m5, nine_from_2_2_m4_at_3_1_m3]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_1_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, -1, -1⟩ =
      ⟨v.r + v.z, v.x - v.y, v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_m2_m2, six_from_2_2_m4_at_0_m2_0, six_from_2_2_m4_at_0_0_m2, six_from_2_2_m4_at_0_0_0, six_from_2_2_m4_at_2_m2_m2, six_from_2_2_m4_at_2_m2_0, six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_2_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, 1, -1⟩ =
      ⟨-v.x + v.y - 2 * v.z, v.r + 2 * v.y + v.z, -2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_0_m2, six_from_2_2_m4_at_0_0_0, six_from_2_2_m4_at_0_2_m2, six_from_2_2_m4_at_0_2_0, six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_2_0_0, six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_2_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_4_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_3_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, -1, -1⟩ =
      ⟨v.r - v.x + v.y + v.z, v.r + v.x - v.y + v.z, -v.x + v.y, v.r + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_m2_m2, six_from_2_2_m4_at_2_m2_0, six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_2_0_0, six_from_2_2_m4_at_4_m2_m2, six_from_2_2_m4_at_4_m2_0, six_from_2_2_m4_at_4_0_m2, six_from_2_2_m4_at_4_0_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_3_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, 1, -1⟩ =
      ⟨-2 * v.x - 2 * v.z, 2 * v.r + 2 * v.y, -2 * v.r - v.x - v.y - 2 * v.z, v.r - 2 * v.x + 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_0_m2, six_from_2_2_m4_at_2_0_0, six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_2_2_0, six_from_2_2_m4_at_4_0_m2, six_from_2_2_m4_at_4_0_0, six_from_2_2_m4_at_4_2_m2, six_from_2_2_m4_at_4_2_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_2_2_m4_at_2_0_m2 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v))
      ⟨2, 0, -2⟩ =
      ⟨8 * v.x - 4 * v.z, -8 * v.r + 4 * v.y, 4 * v.r + 4 * v.x - 4 * v.z, -4 * v.r + 4 * v.x + 4 * v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_2_2_m4_at_1_m1_m3, nine_from_2_2_m4_at_1_m1_m1, nine_from_2_2_m4_at_1_1_m3, nine_from_2_2_m4_at_1_1_m1, nine_from_2_2_m4_at_3_m1_m3, nine_from_2_2_m4_at_3_m1_m1, nine_from_2_2_m4_at_3_1_m3, nine_from_2_2_m4_at_3_1_m1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_4_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 4, -6⟩ = ⟨0, 0, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_0_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 4, -4⟩ = ⟨0, 0, -2 * v.x - 2 * v.y, 2 * v.r - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_2_4_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 4, -6⟩ = ⟨-v.r + v.z, -v.x - v.y, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_2_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 4, -4⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_1_3_m5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, 3, -5⟩ =
      ⟨3 * v.r - 2 * v.y - 3 * v.z, 3 * v.x + 3 * v.y - 2 * v.z, -v.r + v.x + 5 * v.y + v.z, -v.r - v.x - v.y + 5 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_2_m6, six_from_2_2_m4_at_0_2_m4, six_from_2_2_m4_at_0_4_m6, six_from_2_2_m4_at_0_4_m4, six_from_2_2_m4_at_2_2_m6, six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_2_4_m6, six_from_2_2_m4_at_2_4_m4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 4, -2⟩ = ⟨0, 0, -v.r + v.z, -v.x - v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_2_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 4, -2⟩ = ⟨-v.r + v.z, -v.x - v.y, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_2_m4_at_1_3_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, 3, -3⟩ =
      ⟨-3 * v.x - 3 * v.y + 2 * v.z, 3 * v.r - 2 * v.y - 3 * v.z, v.r + v.x + v.y - 5 * v.z, -v.r + v.x + 5 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_2_m4, six_from_2_2_m4_at_0_2_m2, six_from_2_2_m4_at_0_4_m4, six_from_2_2_m4_at_0_4_m2, six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_2_4_m4, six_from_2_2_m4_at_2_4_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_4_m6 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 4, -6⟩ = ⟨v.x + v.y, -v.r + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem six_from_2_2_m4_at_4_4_m4 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 4, -4⟩ = ⟨-2 * v.r + 2 * v.z, -2 * v.x - 2 * v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_from_2_2_m4_at_3_3_m5 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, 3, -5⟩ =
      ⟨3 * v.r - 3 * v.x + v.y - 3 * v.z, 3 * v.r + 3 * v.x + 3 * v.y + v.z, 2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_2_m6, six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_2_4_m6, six_from_2_2_m4_at_2_4_m4, six_from_2_2_m4_at_4_2_m6, six_from_2_2_m4_at_4_2_m4, six_from_2_2_m4_at_4_4_m6, six_from_2_2_m4_at_4_4_m4]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_4_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 4, -2⟩ = ⟨-v.x - v.y, v.r - v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp; ring

theorem nine_from_2_2_m4_at_3_3_m3 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, 3, -3⟩ =
      ⟨3 * v.r + 3 * v.x + 3 * v.y + v.z, -3 * v.r + 3 * v.x - v.y + 3 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r - v.x + v.y + 2 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_2_m4, six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_2_4_m4, six_from_2_2_m4_at_2_4_m2, six_from_2_2_m4_at_4_2_m4, six_from_2_2_m4_at_4_2_m2, six_from_2_2_m4_at_4_4_m4, six_from_2_2_m4_at_4_4_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_2_2_m4_at_2_2_m4 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v))
      ⟨2, 2, -4⟩ =
      ⟨-8 * v.r + 12 * v.x - 8 * v.y - 8 * v.z, -12 * v.r - 8 * v.x + 8 * v.y - 8 * v.z, 12 * v.x + 12 * v.y + 4 * v.z, -12 * v.r - 4 * v.y + 12 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_2_2_m4_at_1_1_m5, nine_from_2_2_m4_at_1_1_m3, nine_from_2_2_m4_at_1_3_m5, nine_from_2_2_m4_at_1_3_m3, nine_from_2_2_m4_at_3_1_m5, nine_from_2_2_m4_at_3_1_m3, nine_from_2_2_m4_at_3_3_m5, nine_from_2_2_m4_at_3_3_m3]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_0_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨0, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_2_2_m4_at_2_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨2, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_1_3_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨1, 3, -1⟩ =
      ⟨-v.r - 2 * v.y + v.z, -v.x - v.y - 2 * v.z, -v.r + v.x - 3 * v.y + v.z, -v.r - v.x - v.y - 3 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_0_2_m2, six_from_2_2_m4_at_0_2_0, six_from_2_2_m4_at_0_4_m2, six_from_2_2_m4_at_0_4_0, six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_2_2_0, six_from_2_2_m4_at_2_4_m2, six_from_2_2_m4_at_2_4_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_2_2_m4_at_4_4_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨2, 2, -4⟩ v) ⟨4, 4, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_two, APFOne.TubeForm.iPow_three, iPow_neg_three_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem nine_from_2_2_m4_at_3_3_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v) ⟨3, 3, -1⟩ =
      ⟨-v.r + v.x - 3 * v.y + v.z, -v.r - v.x - v.y - 3 * v.z, -2 * v.r + v.x - v.y + 2 * v.z, -v.r - 2 * v.x - 2 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_2_2_m4_at_2_2_m2, six_from_2_2_m4_at_2_2_0, six_from_2_2_m4_at_2_4_m2, six_from_2_2_m4_at_2_4_0, six_from_2_2_m4_at_4_2_m2, six_from_2_2_m4_at_4_2_0, six_from_2_2_m4_at_4_4_m2, six_from_2_2_m4_at_4_4_0]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem twelve_from_2_2_m4_at_2_2_m2 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v))
      ⟨2, 2, -2⟩ =
      ⟨-8 * v.r - 8 * v.x + 8 * v.y, 8 * v.r - 8 * v.x + 8 * v.z, -8 * v.y, -8 * v.z⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [nine_from_2_2_m4_at_1_1_m3, nine_from_2_2_m4_at_1_1_m1, nine_from_2_2_m4_at_1_3_m3, nine_from_2_2_m4_at_1_3_m1, nine_from_2_2_m4_at_3_1_m3, nine_from_2_2_m4_at_3_1_m1, nine_from_2_2_m4_at_3_3_m3, nine_from_2_2_m4_at_3_3_m1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    APFOne.TubeForm.iPow_neg_two, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem fifteen_from_2_2_m4_at_1_1_m3_against (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks
      (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v)))
      ⟨1, 1, -3⟩) =
      ⟨0, 0, 24 * v.r + 32 * v.x - 8 * v.y + 16 * v.z, -32 * v.r + 24 * v.x - 16 * v.y - 8 * v.z⟩ := by
  generalize hψ : runThrough tubeFormLinks APFSib.Holonomy.threeTicks (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩ v)) = ψ
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [← hψ, twelve_from_2_2_m4_at_2_0_m4, twelve_from_2_2_m4_at_2_0_m2, twelve_from_2_2_m4_at_2_2_m4, twelve_from_2_2_m4_at_2_2_m2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring


/-! B. The words at the origin. -/

theorem runThrough_repFirstA (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L repFirstA ψ = runThrough L APFSib.Holonomy.nineTicks
      (onlyAt ⟨1, 1, -3⟩ (APFPaper6.MarkWorld.partOn false (runThrough L APFSib.Holonomy.nineTicks ψ ⟨1, 1, -3⟩))) := by
  simp only [repFirstA, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem runThrough_repFirstB (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L repFirstB ψ = runThrough L APFSib.Holonomy.threeTicks (runThrough L APFSib.Holonomy.nineTicks
      (onlyAt ⟨0, 2, -2⟩ (APFPaper6.MarkWorld.partOn true
        (runThrough L APFSib.Holonomy.threeTicks (runThrough L APFSib.Holonomy.nineTicks ψ) ⟨0, 2, -2⟩)))) := by
  simp only [repFirstB, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem runThrough_undoSecondA (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L undoSecondA ψ = runThrough L APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, -3⟩
      (APFPaper6.MarkWorld.partOn false (runThrough L APFSib.Holonomy.threeTicks
        (runThrough L APFSib.Holonomy.threeTicks (runThrough L APFSib.Holonomy.nineTicks (onlyAt ⟨2, 2, -4⟩
          (APFPaper6.MarkWorld.partOn true (runThrough L APFSib.Holonomy.threeTicks (onlyAt ⟨1, 1, -3⟩
            (APFPaper6.MarkWorld.partOn false (runThrough L APFSib.Holonomy.nineTicks ψ ⟨1, 1, -3⟩)))
            ⟨2, 2, -4⟩))))) ⟨1, 1, -3⟩))) := by
  simp only [undoSecondA, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem repFirstA_acts_at_the_origin_by_its_matrix (v : Num4) :
    cpart (runThrough tubeFormLinks repFirstA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = repMatA *ᵥ cpart v := by
  rw [runThrough_repFirstA, nine_from_0_0_0_at_1_1_m3, nine_from_1_1_m3_at_0_0_0]
  ext i
  fin_cases i <;> simp [cpart, repMatA, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem repFirstB_acts_at_the_origin_by_its_matrix (v : Num4) :
    cpart (runThrough tubeFormLinks repFirstB (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = repMatB *ᵥ cpart v := by
  rw [runThrough_repFirstB, twelve_from_0_0_0_at_0_2_m2_with, twelve_from_0_2_m2_at_0_0_0]
  ext i
  fin_cases i <;> simp [cpart, repMatB, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem undoSecondA_acts_at_the_origin_by_its_matrix (v : Num4) :
    cpart (runThrough tubeFormLinks undoSecondA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = undoMatSA *ᵥ cpart v := by
  rw [runThrough_undoSecondA, nine_from_0_0_0_at_1_1_m3, three_from_1_1_m3_at_2_2_m4,
    fifteen_from_2_2_m4_at_1_1_m3_against, nine_from_1_1_m3_at_0_0_0]
  ext i
  fin_cases i <;> simp [cpart, undoMatSA, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

/-! C. Segments on the two opposite corners. -/

theorem both_ways_words_exchanged_act_by_two_matrices (l : List OneStep) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ v : Num4, cpart (runThrough tubeFormLinks l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = M *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) :
    toC (runSecond tubeFormLinks l (runFirst tubeFormLinks sixTickList
      (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) =
        (secondM M * firstM F00) *ᵥ toC J := by
  rw [both_ways_words_from_both_ways_at_a_place,
    APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) M hM,
    APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks sixTickList (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩)
      F00 six_ticks_at_the_class_place_00,
    Matrix.mulVec_mulVec]

theorem an_exchanged_segment_on_opposite_corners (l : List OneStep) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ v : Num4, cpart (runThrough tubeFormLinks l (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = M *ᵥ cpart v)
    (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (swapSegment l J) (0, 1) = -4 * I * M 1 1 * toC J (0, 1) ∧
      toC (swapSegment l J) (1, 0) = (2 + 2 * I) * M 0 1 * toC J (0, 1) + (-2 - 2 * I) * M 0 0 * toC J (1, 0) ∧
      toC (swapSegment l J) (0, 0) = 0 ∧ toC (swapSegment l J) (1, 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := APFOne.TieLoop.the_pair_making_on_opposite_sides_keeps_two_corners
    (runSecond tubeFormLinks l (runFirst tubeFormLinks sixTickList
      (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)
  refine ⟨?_, ?_, h3, h4⟩
  · rw [swapSegment, h1, both_ways_words_exchanged_act_by_two_matrices l M hM,
      APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]
    simp [F00]
  · rw [swapSegment, h2, both_ways_words_exchanged_act_by_two_matrices l M hM,
      APFOne.TieLoop.two_matrices_at_a_corner, h00, h11]
    simp [F00]

/-! D. The repeat and the undoing word on the opposite corners. -/

theorem the_plane_repeat_on_opposite_corners (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0)
    (h11 : toC J (1, 1) = 0) :
    toC (planeRepeat J) (0, 1) = (-2048 + 1536 * I) * toC J (0, 1) ∧
      toC (planeRepeat J) (1, 0) = 2560 * I * toC J (1, 0) ∧
      toC (planeRepeat J) (0, 0) = 0 ∧ toC (planeRepeat J) (1, 1) = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := APFOne.TieUndo.a_segment_on_opposite_corners repFirstA repMatA
    repFirstA_acts_at_the_origin_by_its_matrix J h00 h11
  obtain ⟨b1, b2, b3, b4⟩ := APFOne.TieUndo.a_segment_on_opposite_corners repFirstB repMatB
    repFirstB_acts_at_the_origin_by_its_matrix (APFOne.TieUndo.tieSegment repFirstA J) a3 a4
  unfold planeRepeat
  refine ⟨?_, ?_, b3, b4⟩
  · rw [b1, a1, a2]; simp [repMatA, repMatB]; apply Complex.ext <;> simp <;> ring
  · rw [b2, a2]; simp [repMatA, repMatB]; apply Complex.ext <;> simp <;> ring

theorem the_plane_undo_on_opposite_corners (J : APFPaper6.TwoWays.Joint2) (h00 : toC J (0, 0) = 0)
    (h11 : toC J (1, 1) = 0) :
    toC (planeUndo J) (0, 1) = (-81920 - 61440 * I) * toC J (0, 1) ∧
      toC (planeUndo J) (1, 0) = -102400 * I * toC J (1, 0) ∧
      toC (planeUndo J) (0, 0) = 0 ∧ toC (planeUndo J) (1, 1) = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := an_exchanged_segment_on_opposite_corners undoSecondA undoMatSA
    undoSecondA_acts_at_the_origin_by_its_matrix J h00 h11
  obtain ⟨b1, b2, b3, b4⟩ := an_exchanged_segment_on_opposite_corners repFirstB repMatB
    repFirstB_acts_at_the_origin_by_its_matrix (swapSegment undoSecondA J) a3 a4
  unfold planeUndo
  refine ⟨?_, ?_, b3, b4⟩
  · rw [b1, a1]; simp [undoMatSA, repMatB]; apply Complex.ext <;> simp <;> ring
  · rw [b2, a1, a2]; simp [undoMatSA, repMatB]; apply Complex.ext <;> simp <;> ring

theorem the_undoing_word_after_the_plane_repeat_is_262144000_times_the_joint (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (planeUndo (planeRepeat J)) (0, 1) = 262144000 * toC J (0, 1) ∧
      toC (planeUndo (planeRepeat J)) (1, 0) = 262144000 * toC J (1, 0) ∧
      toC (planeUndo (planeRepeat J)) (0, 0) = 0 ∧ toC (planeUndo (planeRepeat J)) (1, 1) = 0 := by
  obtain ⟨k1, k2, k3, k4⟩ := the_plane_repeat_on_opposite_corners J h00 h11
  obtain ⟨u1, u2, u3, u4⟩ := the_plane_undo_on_opposite_corners (planeRepeat J) k3 k4
  refine ⟨?_, ?_, u3, u4⟩
  · rw [u1, k1]; apply Complex.ext <;> simp <;> ring
  · rw [u2, k2]; apply Complex.ext <;> simp <;> ring

theorem the_plane_repeat_after_the_undoing_word_is_262144000_times_the_joint (J : APFPaper6.TwoWays.Joint2)
    (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (planeRepeat (planeUndo J)) (0, 1) = 262144000 * toC J (0, 1) ∧
      toC (planeRepeat (planeUndo J)) (1, 0) = 262144000 * toC J (1, 0) ∧
      toC (planeRepeat (planeUndo J)) (0, 0) = 0 ∧ toC (planeRepeat (planeUndo J)) (1, 1) = 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := the_plane_undo_on_opposite_corners J h00 h11
  obtain ⟨k1, k2, k3, k4⟩ := the_plane_repeat_on_opposite_corners (planeUndo J) u3 u4
  refine ⟨?_, ?_, k3, k4⟩
  · rw [k1, u1]; apply Complex.ext <;> simp <;> ring
  · rw [k2, u2]; apply Complex.ext <;> simp <;> ring

/-! E. The maps of the two opposite corners. -/

theorem the_plane_repeat_is_a_ledger_similitude :
    planeRepMatᴴ * planeRepMat = (6553600 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRepMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    apply Complex.ext <;> simp <;> ring

theorem the_plane_undo_is_forty_times_the_repeats_adjoint : planeUndoMat = (40 : ℂ) • planeRepMatᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRepMat, planeUndoMat, conjTranspose_apply] <;>
    apply Complex.ext <;> simp <;> ring

theorem the_two_plane_maps_multiply_to_262144000_in_either_order :
    planeUndoMat * planeRepMat = (262144000 : ℂ) • 1 ∧ planeRepMat * planeUndoMat = (262144000 : ℂ) • 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [planeRepMat, planeUndoMat, Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> ring

/-! F. The turn is of infinite order. -/

theorem powers_of_three_plus_four_i (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℤ, (3 + 4 * I) ^ n = (a : ℂ) + (b : ℂ) * I ∧ a % 5 = 3 ∧ b % 5 = 4 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨3, 4, by simp, by norm_num, by norm_num⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := ih hk
      refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
      rw [pow_succ, hab]
      apply Complex.ext <;> simp <;> ring

theorem three_plus_four_i_to_a_power_is_not_five_to_it (n : ℕ) (hn : 0 < n) : (3 + 4 * I) ^ n ≠ (5 : ℂ) ^ n := by
  obtain ⟨a, b, hab, -, hb⟩ := powers_of_three_plus_four_i n hn
  intro h
  have him := congrArg Complex.im (hab.symm.trans h)
  have h5 : ((5 : ℂ) ^ n).im = 0 := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [h5] at him
  simp at him
  rw [him] at hb
  norm_num at hb

theorem the_corners_numbers_differ_in_every_power (n : ℕ) (hn : 0 < n) :
    (planeRepMat 0 0) ^ n ≠ (planeRepMat 1 1) ^ n := by
  have e0 : planeRepMat 0 0 = (512 * I) * (3 + 4 * I) := by
    simp [planeRepMat]; apply Complex.ext <;> simp <;> ring
  have e1 : planeRepMat 1 1 = (512 * I) * 5 := by
    simp [planeRepMat]; ring
  rw [e0, e1]
  intro h
  rw [mul_pow (512 * I) (3 + 4 * I), mul_pow (512 * I) 5] at h
  have hc : (512 * I) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  exact three_plus_four_i_to_a_power_is_not_five_to_it n hn (mul_left_cancel₀ hc h)

/-! G. The theorem of the file. -/

theorem at_the_origin_the_tie_is_a_ledger_similitude_on_the_whole_two_corner_plane_and_an_undoing_word_is_forty_times_its_adjoint :
    (∀ v : Num4, cpart (runThrough tubeFormLinks repFirstA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = repMatA *ᵥ cpart v) ∧
    (∀ v : Num4, cpart (runThrough tubeFormLinks repFirstB (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = repMatB *ᵥ cpart v) ∧
    (∀ v : Num4, cpart (runThrough tubeFormLinks undoSecondA (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      undoMatSA *ᵥ cpart v) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (planeRepeat J) (0, 1) = (-2048 + 1536 * I) * toC J (0, 1) ∧
      toC (planeRepeat J) (1, 0) = 2560 * I * toC J (1, 0) ∧
      toC (planeRepeat J) (0, 0) = 0 ∧ toC (planeRepeat J) (1, 1) = 0) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (planeUndo J) (0, 1) = (-81920 - 61440 * I) * toC J (0, 1) ∧
      toC (planeUndo J) (1, 0) = -102400 * I * toC J (1, 0) ∧
      toC (planeUndo J) (0, 0) = 0 ∧ toC (planeUndo J) (1, 1) = 0) ∧
    (∀ J : APFPaper6.TwoWays.Joint2, toC J (0, 0) = 0 → toC J (1, 1) = 0 →
      toC (planeUndo (planeRepeat J)) (0, 1) = 262144000 * toC J (0, 1) ∧
      toC (planeUndo (planeRepeat J)) (1, 0) = 262144000 * toC J (1, 0) ∧
      toC (planeRepeat (planeUndo J)) (0, 1) = 262144000 * toC J (0, 1) ∧
      toC (planeRepeat (planeUndo J)) (1, 0) = 262144000 * toC J (1, 0)) ∧
    planeRepMatᴴ * planeRepMat = (6553600 : ℂ) • 1 ∧
    planeUndoMat = (40 : ℂ) • planeRepMatᴴ ∧
    (planeUndoMat * planeRepMat = (262144000 : ℂ) • 1 ∧ planeRepMat * planeUndoMat = (262144000 : ℂ) • 1) ∧
    (∀ n : ℕ, 0 < n → (planeRepMat 0 0) ^ n ≠ (planeRepMat 1 1) ^ n) :=
  ⟨repFirstA_acts_at_the_origin_by_its_matrix, repFirstB_acts_at_the_origin_by_its_matrix,
    undoSecondA_acts_at_the_origin_by_its_matrix,
    fun J h00 h11 => the_plane_repeat_on_opposite_corners J h00 h11,
    fun J h00 h11 => the_plane_undo_on_opposite_corners J h00 h11,
    fun J h00 h11 => ⟨(the_undoing_word_after_the_plane_repeat_is_262144000_times_the_joint J h00 h11).1,
      (the_undoing_word_after_the_plane_repeat_is_262144000_times_the_joint J h00 h11).2.1,
      (the_plane_repeat_after_the_undoing_word_is_262144000_times_the_joint J h00 h11).1,
      (the_plane_repeat_after_the_undoing_word_is_262144000_times_the_joint J h00 h11).2.1⟩,
    the_plane_repeat_is_a_ledger_similitude, the_plane_undo_is_forty_times_the_repeats_adjoint,
    the_two_plane_maps_multiply_to_262144000_in_either_order, the_corners_numbers_differ_in_every_power⟩

end APFOne.TiePlane
