/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_clause_14_under_the_tube_form_at_every_place_an_undoing_word_turns_by_the_conjugate_so_with_the_loop_word_it_makes_five_in_either_order_and_every_integer_count_is_a_word
title: K3's clause 14 at the tube form, for one way. At every place an undoing word multiplies the part with the axis by 2 minus or plus i, the conjugate of what the place's loop word multiplies it by. So the loop word and its undoing word, in either order, multiply it by five, a real number: the identity up to a real factor, and every record weight after any completion is twenty-five times what the completion alone leaves. The undoing number is the loop number's adjoint for the ledger's real form, and every integer count of the place's turn is the action of a word
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 16:41 Pacific: "Proceed", after the builder's MSG_095 (16:32), whose
 proposed split gives this seat clause 14 at the tube form ("whether some word undoes the loop word up to a real
 factor, and what Paper 5's reversal-as-inverse then asks"), then the integer counts. Paper 5 Supplement v7.33
 (sha256 31281a16...): the relative-loop group theorem, whose premise is that "the reversed loop closes to the
 contextual identity (reversal is the inverse)" (lines 1511 to 1532), and the reversible ledger isometry,
 T^sharp = T^-1 from Q2 (lines 1660 to 1680). This seat's files of 15:21 and 15:33; its script of 16:44. The
 builder's passes 240, 245 and 249.
status: Theorems about the SUPPLIED world of record under the tube form, one way. No declared input is used.
 Nothing is derived from the inputs. Nothing here certifies a physical interface.
statement: in words.
 1. At each class, the undoing word (ten ticks, a making one step back along the first and third axes, two
    ticks, a making at the place) multiplies the part with the axis at the place by 2 + i at (0, 0) and (1, 1)
    and by 2 - i at (1, 0) and (0, 1), and leaves nought elsewhere. At every place, its class's word moved there
    does the same at the place: 2 minus turnSign times i, the conjugate of the loop word's 2 plus turnSign times i.
 2. At every place, the loop word then the undoing word, and the undoing word then the loop word, each multiply
    the part with the axis by five and leave nought elsewhere.
 3. So, on a number held at the place as its part with the axis, either order followed by any list of steps
    leaves every record weight, at every place and on either side, twenty-five times what the list alone leaves.
 4. The undoing word n times over multiplies the part with the axis n times over by its number.
 5. With the ledger's real form Re(conj x y) on the plane of the part, multiplying by the undoing number is the
    adjoint of multiplying by the loop number, and the two numbers multiply to five.
 6. For every whole number m, positive, nought or negative, some word of one way (the loop word 2m times over,
    or the undoing word -2m times over) multiplies the part with the axis by five to the size of m times u to
    the m, where u is the three-four-five turn or its conjugate as the place's turn is.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. The undoing word is not the loop word
 run back, which is not a word of the world. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFSib_clause_13_by_math_under_the_tube_form_no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word_only_its_size_so_for_one_way_its_circle_is_a_common_phase
import Definitions.Def_APFSib_AnUndoingWordForEachClassOfPlaceUnderTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm APFSib.TubeLoops

namespace APFSib.TubeUndo

theorem iPow_two_eq (q : Num4) : iPow 2 q = ⟨-q.r, -q.x, -q.y, -q.z⟩ := by
  have h : (2 : ZMod 4) = -2 := by decide
  rw [h]; exact iPow_neg_two q

theorem runThrough_one_tick (L : APFOne.Quarter.LinksQ) (k : Fin 3) (ψ : V3 → Num4) :
    runThrough L [.tick k] ψ = tickThrough k (L k) ψ := rfl

theorem six_ticks_from_0_0_0_at_0_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_ticks_from_0_0_0_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = ⟨4 * v.x, -4 * v.r, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z, 2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_0_0_at_0_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 2, -2⟩ = ⟨-v.x - v.y, v.r - v.z, v.r - v.z, v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_0_0_0_at_0_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, -2⟩ = ⟨2 * v.z, -2 * v.y, -v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_0_0_at_m2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 2, 0⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_0_0_at_m2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_0_0_0_at_m2_2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 2, -2⟩ = ⟨0, 0, v.x + v.y, -v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_0_0_0_at_m2_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨-2, 0, -2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_full_from_0_0_0_at_m1_1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨-1, 1, -1⟩ = ⟨3 * v.x + 3 * v.y - 2 * v.z, -3 * v.r + 2 * v.y + 3 * v.z, -v.r - v.x - v.y + 5 * v.z, v.r - v.x - 5 * v.y - v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  simp only [six_ticks_from_0_0_0_at_0_2_0, six_ticks_from_0_0_0_at_0_0_0, six_ticks_from_0_0_0_at_0_2_m2, six_ticks_from_0_0_0_at_0_0_m2, six_ticks_from_0_0_0_at_m2_2_0, six_ticks_from_0_0_0_at_m2_0_0, six_ticks_from_0_0_0_at_m2_2_m2, six_ticks_from_0_0_0_at_m2_0_m2]
  simp only [iPow_zero, iPow_neg_one, trueFrom,
    APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem ten_from_0_0_0_at_m1_0_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks tenTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨-1, 0, -1⟩) = ⟨0, 0, v.r + 2 * v.x - 2 * v.y - 3 * v.z, -2 * v.r + v.x + 3 * v.y - 2 * v.z⟩ := by
  rw [tenTicks, APFSib.Holonomy.runThrough_append, runThrough_one_tick]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.behind_one_eq]
  norm_num
  simp only [trueFrom, APFPaper6.MarkWorld.partOn]
  rw [nine_full_from_0_0_0_at_m1_1_m1]
  simp only [iPow_zero,
    APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem two_from_m1_0_m1_at_0_0_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks twoTicks (onlyAt ⟨-1, 0, -1⟩ v) ⟨0, 0, 0⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [twoTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem six_ticks_from_1_0_0_at_1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩ = ⟨2 * v.r + 2 * v.x - 2 * v.y - 2 * v.z, -2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -2, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_ticks_from_1_0_0_at_1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, -2⟩ = ⟨v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨1, -2, -2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.x + v.y, v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_m1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_0_0_at_m1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_full_from_1_0_0_at_0_m1_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨0, -1, -1⟩ = ⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, -2 * v.r + 6 * v.y, -2 * v.x + 6 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  simp only [six_ticks_from_1_0_0_at_1_0_0, six_ticks_from_1_0_0_at_1_m2_0, six_ticks_from_1_0_0_at_1_0_m2, six_ticks_from_1_0_0_at_1_m2_m2, six_ticks_from_1_0_0_at_m1_0_0, six_ticks_from_1_0_0_at_m1_m2_0, six_ticks_from_1_0_0_at_m1_0_m2, six_ticks_from_1_0_0_at_m1_m2_m2]
  simp only [iPow_zero, APFOne.Mirror.iPow_one_eq, iTurn_apply, trueFrom,
    APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem ten_from_1_0_0_at_0_0_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks tenTicks (onlyAt ⟨1, 0, 0⟩ v) ⟨0, 0, -1⟩) = ⟨2 * v.r + v.x - v.y - 4 * v.z, -v.r + 2 * v.x + 4 * v.y - v.z, 0, 0⟩ := by
  rw [tenTicks, APFSib.Holonomy.runThrough_append, runThrough_one_tick]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.behind_one_eq]
  norm_num
  simp only [trueFrom, APFPaper6.MarkWorld.partOn]
  rw [nine_full_from_1_0_0_at_0_m1_m1]
  simp only [iPow_zero,
    APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem two_from_0_0_m1_at_1_0_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks twoTicks (onlyAt ⟨0, 0, -1⟩ v) ⟨1, 0, 0⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [twoTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem six_ticks_from_0_1_0_at_0_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩ = ⟨4 * v.x, -4 * v.r, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 2 * v.r - 2 * v.x - 2 * v.y + 2 * v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_1_0_at_0_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_ticks_from_0_1_0_at_0_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, -2⟩ = ⟨2 * v.z, -2 * v.y, v.r + v.x + v.y + v.z, -v.r + v.x - v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_1_0_at_0_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨0, -1, -2⟩ = ⟨-v.x + v.y, v.r + v.z, -v.r - v.z, -v.x + v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_1_0_at_m2_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_0_1_0_at_m2_m1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -1, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_1_0_at_m2_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, 1, -2⟩ = ⟨0, 0, -2 * v.z, 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_0_1_0_at_m2_m1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 1, 0⟩ v) ⟨-2, -1, -2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_two_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem nine_full_from_0_1_0_at_m1_0_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, 0, -1⟩ = ⟨3 * v.r - 2 * v.y + 3 * v.z, 3 * v.x - 3 * v.y - 2 * v.z, -v.r - v.x + 5 * v.y - v.z, v.r - v.x + v.y + 5 * v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  simp only [six_ticks_from_0_1_0_at_0_1_0, six_ticks_from_0_1_0_at_0_m1_0, six_ticks_from_0_1_0_at_0_1_m2, six_ticks_from_0_1_0_at_0_m1_m2, six_ticks_from_0_1_0_at_m2_1_0, six_ticks_from_0_1_0_at_m2_m1_0, six_ticks_from_0_1_0_at_m2_1_m2, six_ticks_from_0_1_0_at_m2_m1_m2]
  simp only [iPow_zero, APFOne.Mirror.iPow_one_eq, iTurn_apply, trueFrom,
    APFPaper6.MarkWorld.relay]
  ext <;> simp [iPow_zero] <;> ring

theorem ten_from_0_1_0_at_m1_1_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks tenTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨-1, 1, -1⟩) = ⟨2 * v.r + v.x - 3 * v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - 3 * v.z, 0, 0⟩ := by
  rw [tenTicks, APFSib.Holonomy.runThrough_append, runThrough_one_tick]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.behind_one_eq]
  norm_num
  simp only [trueFrom, APFPaper6.MarkWorld.partOn]
  rw [nine_full_from_0_1_0_at_m1_0_m1]
  simp only [iPow_zero,
    APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem two_from_m1_1_m1_at_0_1_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks twoTicks (onlyAt ⟨-1, 1, -1⟩ v) ⟨0, 1, 0⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [twoTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem six_ticks_from_1_1_0_at_1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 3, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_ticks_from_1_1_0_at_1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩ = ⟨-2 * v.r + 2 * v.x + 2 * v.y - 2 * v.z, -2 * v.r - 2 * v.x + 2 * v.y + 2 * v.z, 4 * v.z, -4 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_1_0_at_1_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 3, -2⟩ = ⟨-v.x - v.y, v.r - v.z, -v.x - v.y, v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_1_0_at_1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, -2⟩ = ⟨-v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z, 2 * v.x, -2 * v.r⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_1_0_at_m1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, 0⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_1_0_at_m1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_1_0_at_m1_3_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, -2⟩ = ⟨0, 0, v.x + v.y, -v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_1_0_at_m1_1_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, -2⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem nine_full_from_1_1_0_at_0_2_m1 (v : Num4) :
    runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨0, 2, -1⟩ = ⟨-v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r - v.x + v.y + 2 * v.z, -2 * v.x + 6 * v.z, 2 * v.r - 6 * v.y⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq]
  norm_num
  simp only [six_ticks_from_1_1_0_at_1_3_0, six_ticks_from_1_1_0_at_1_1_0, six_ticks_from_1_1_0_at_1_3_m2, six_ticks_from_1_1_0_at_1_1_m2, six_ticks_from_1_1_0_at_m1_3_0, six_ticks_from_1_1_0_at_m1_1_0, six_ticks_from_1_1_0_at_m1_3_m2, six_ticks_from_1_1_0_at_m1_1_m2]
  simp only [iPow_zero, iPow_neg_one, trueFrom,
    APFPaper6.MarkWorld.relay]
  ext <;> simp [iPow_zero] <;> ring

theorem ten_from_1_1_0_at_0_1_m1 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks tenTicks (onlyAt ⟨1, 1, 0⟩ v) ⟨0, 1, -1⟩) = ⟨0, 0, v.r + 2 * v.x - 4 * v.y - v.z, -2 * v.r + v.x + v.y - 4 * v.z⟩ := by
  rw [tenTicks, APFSib.Holonomy.runThrough_append, runThrough_one_tick]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.behind_one_eq]
  norm_num
  simp only [trueFrom, APFPaper6.MarkWorld.partOn]
  rw [nine_full_from_1_1_0_at_0_2_m1]
  simp only [iPow_zero,
    APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem two_from_0_1_m1_at_1_1_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks twoTicks (onlyAt ⟨0, 1, -1⟩ v) ⟨1, 1, 0⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [twoTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem runThrough_undoShape (L : APFOne.Quarter.LinksQ) (c m : V3) (s : Bool) (ψ : V3 → Num4) :
    runThrough L (undoShape c m s) ψ = onlyAt c (APFPaper6.MarkWorld.partOn true (runThrough L twoTicks
      (onlyAt m (APFPaper6.MarkWorld.partOn s (runThrough L tenTicks
        (onlyAt c (APFPaper6.MarkWorld.partOn true (ψ c))) m))) c)) := by
  simp only [undoShape, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem the_undoing_word_of_the_class_nought_nought_multiplies_the_part_with_the_axis_by_two_plus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks undo00 ψ =
      onlyAt ⟨0, 0, 0⟩ (mulBy 2 1 (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩))) := by
  rw [undo00, runThrough_undoShape, ten_from_0_0_0_at_m1_0_m1, two_from_m1_0_m1_at_0_0_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem the_undoing_word_of_the_class_one_nought_multiplies_the_part_with_the_axis_by_two_minus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks undo10 ψ =
      onlyAt ⟨1, 0, 0⟩ (mulBy 2 (-1) (APFPaper6.MarkWorld.partOn true (ψ ⟨1, 0, 0⟩))) := by
  rw [undo10, runThrough_undoShape, ten_from_1_0_0_at_0_0_m1, two_from_0_0_m1_at_1_0_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem the_undoing_word_of_the_class_nought_one_multiplies_the_part_with_the_axis_by_two_minus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks undo01 ψ =
      onlyAt ⟨0, 1, 0⟩ (mulBy 2 (-1) (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 1, 0⟩))) := by
  rw [undo01, runThrough_undoShape, ten_from_0_1_0_at_m1_1_m1, two_from_m1_1_m1_at_0_1_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem the_undoing_word_of_the_class_one_one_multiplies_the_part_with_the_axis_by_two_plus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks undo11 ψ =
      onlyAt ⟨1, 1, 0⟩ (mulBy 2 1 (APFPaper6.MarkWorld.partOn true (ψ ⟨1, 1, 0⟩))) := by
  rw [undo11, runThrough_undoShape, ten_from_1_1_0_at_0_1_m1, two_from_0_1_m1_at_1_1_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem the_undoing_word_of_a_places_class_multiplies_the_part_with_the_axis (p : V3) (χ : V3 → Num4) :
    runThrough tubeFormLinks (undoClassWord (classOf p)) χ =
      onlyAt (classOf p) (mulBy 2 (-turnSign p) (APFPaper6.MarkWorld.partOn true (χ (classOf p)))) := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · have e : classOf p = ⟨0, 0, 0⟩ := by simp [classOf, hx, hy]
    have es : -turnSign p = 1 := by simp [turnSign, hx, hy]
    rw [e, es, show undoClassWord ⟨0, 0, 0⟩ = undo00 by simp [undoClassWord]]
    exact the_undoing_word_of_the_class_nought_nought_multiplies_the_part_with_the_axis_by_two_plus_i χ
  · have e : classOf p = ⟨0, 1, 0⟩ := by simp [classOf, hx, hy]
    have es : -turnSign p = -1 := by simp [turnSign, hx, hy]
    rw [e, es, show undoClassWord ⟨0, 1, 0⟩ = undo01 by simp [undoClassWord]]
    exact the_undoing_word_of_the_class_nought_one_multiplies_the_part_with_the_axis_by_two_minus_i χ
  · have e : classOf p = ⟨1, 0, 0⟩ := by simp [classOf, hx, hy]
    have es : -turnSign p = -1 := by simp [turnSign, hx, hy]
    rw [e, es, show undoClassWord ⟨1, 0, 0⟩ = undo10 by simp [undoClassWord]]
    exact the_undoing_word_of_the_class_one_nought_multiplies_the_part_with_the_axis_by_two_minus_i χ
  · have e : classOf p = ⟨1, 1, 0⟩ := by simp [classOf, hx, hy]
    have es : -turnSign p = 1 := by simp [turnSign, hx, hy]
    rw [e, es, show undoClassWord ⟨1, 1, 0⟩ = undo11 by simp [undoClassWord]]
    exact the_undoing_word_of_the_class_one_one_multiplies_the_part_with_the_axis_by_two_plus_i χ

/-- At every place under the tube form, the undoing word multiplies the part with the axis by the conjugate of
what the loop word multiplies it by: 2 minus or plus i. -/
theorem at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i
    (p : V3) (ψ : V3 → Num4) :
    runThrough tubeFormLinks (undoAt p) ψ =
      onlyAt p (mulBy 2 (-turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p))) := by
  set c := classOf p with hc
  set a := vsub p c with ha
  have hx : a.x % 2 = 0 := by simp only [ha, hc, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, hc, vsub, classOf]; omega
  obtain ⟨g, hg⟩ := (APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree
    (pullLinks a tubeFormLinks) tubeFormLinks).2
    (the_tube_form_read_from_places_moved_by_an_even_step_has_the_tube_forms_loop_counts a hx hy)
  have hp : vadd c a = p := by rw [ha, vadd_vsub_self]
  have hca : vsub p a = c := by
    rw [ha]; ext <;> simp only [vsub] <;> ring
  set ψ0 : V3 → Num4 := fun q => ψ (vadd q a) with hψ0
  have hψ : ψ = moveField a ψ0 := by funext q; simp only [moveField, hψ0, APFOne.TubeForm.vadd_vsub]
  have hψ0' : ψ0 = turnAtEach g (turnAtEach (-g) ψ0) := by
    funext q; simp only [turnAtEach, Pi.neg_apply, ← iPow_add, add_neg_cancel, iPow_zero]
  have hw : undoAt p = moveWord a (undoClassWord c) := rfl
  rw [hw]
  conv_lhs => rw [hψ, runThrough_move, ← hg, hψ0', APFOne.Mirror.runThrough_turned,
    the_undoing_word_of_a_places_class_multiplies_the_part_with_the_axis]
  funext q
  simp only [moveField, turnAtEach, onlyAt]
  by_cases hq : q = p
  · rw [hq, if_pos hca, if_pos rfl, hca]
    have e1 : ψ0 c = ψ p := by simp only [hψ0, hp]
    rw [← hc, e1]
    exact a_turn_passes_through_the_making_and_the_multiplication 2 (-turnSign p) (g c) (ψ p)
  · have hne : vsub q a ≠ c := by
      intro h; apply hq; rw [← hp, ← h, APFOne.TubeForm.vadd_vsub]
    rw [if_neg hne, if_neg hq, iPow_zero_num]

theorem mulBy_mulBy (a b c d : ℤ) (q : Num4) : mulBy a b (mulBy c d q) = mulBy (a * c - b * d) (a * d + b * c) q := by
  simp only [mulBy]
  ext <;> simp <;> ring

theorem the_two_multiplications_make_five (p : V3) (q : Num4) :
    mulBy 2 (-turnSign p) (mulBy 2 (turnSign p) q) = mulBy 5 0 q ∧
      mulBy 2 (turnSign p) (mulBy 2 (-turnSign p) q) = mulBy 5 0 q := by
  rcases turnSign_cases p with h | h <;> rw [h, mulBy_mulBy, mulBy_mulBy] <;> norm_num

/-- K3's clause 14 at every place, as a matrix identity: the loop word followed by the undoing word, and the
undoing word followed by the loop word, each multiply the part with the axis by five, a real number. -/
theorem at_every_place_the_loop_word_and_its_undoing_word_make_five_in_either_order (p : V3) (ψ : V3 → Num4) :
    runThrough tubeFormLinks (wordAt p ++ undoAt p) ψ = onlyAt p (mulBy 5 0 (APFPaper6.MarkWorld.partOn true (ψ p))) ∧
      runThrough tubeFormLinks (undoAt p ++ wordAt p) ψ =
        onlyAt p (mulBy 5 0 (APFPaper6.MarkWorld.partOn true (ψ p))) := by
  have h0 : ∀ w : Num4, onlyAt p w p = w := fun w => by simp [onlyAt]
  constructor
  · rw [APFSib.Holonomy.runThrough_append,
      at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i,
      at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i,
      h0, partOn_true_mulBy_partOn_true, (the_two_multiplications_make_five p _).1]
  · rw [APFSib.Holonomy.runThrough_append,
      at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i,
      at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i,
      h0, partOn_true_mulBy_partOn_true, (the_two_multiplications_make_five p _).2]

/-- And so, after either order and then any list of steps, every record weight is twenty-five times what the list
alone leaves: the same record shares as the list alone. -/
theorem after_the_loop_word_and_its_undoing_word_any_list_leaves_twenty_five_times_every_record_weight
    (p : V3) (v : Num4) (l : List OneStep) (s : Bool) (q : V3) :
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks ((wordAt p ++ undoAt p) ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
      25 * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) ∧
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks ((undoAt p ++ wordAt p) ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
      25 * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) := by
  have hpp : ∀ w : Num4, APFPaper6.MarkWorld.partOn true (onlyAt p (APFPaper6.MarkWorld.partOn true w) p) =
      APFPaper6.MarkWorld.partOn true w := fun w => by simp [onlyAt, APFPaper6.MarkWorld.partOn]
  have key : ∀ w : Num4, weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
      (onlyAt p (mulBy 5 0 (APFPaper6.MarkWorld.partOn true w))) q)) =
      25 * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
        (onlyAt p (APFPaper6.MarkWorld.partOn true w)) q)) := fun w => by
    rw [onlyAt_mulBy, a_list_of_steps_through_any_links_commutes_with_multiplying_both_parts,
      the_weight_of_a_part_multiplied_by_a_plus_b_i]
    norm_num
  constructor
  · rw [APFSib.Holonomy.runThrough_append, (at_every_place_the_loop_word_and_its_undoing_word_make_five_in_either_order
      p _).1, hpp, key]
  · rw [APFSib.Holonomy.runThrough_append, (at_every_place_the_loop_word_and_its_undoing_word_make_five_in_either_order
      p _).2, hpp, key]

theorem at_every_place_the_undoing_word_n_times_over_multiplies_n_times (p : V3) (n : ℕ) (v : Num4) :
    runThrough tubeFormLinks (undoPowAt p n) (onlyAt p (APFPaper6.MarkWorld.partOn true v)) =
      onlyAt p ((mulBy 2 (-turnSign p))^[n] (APFPaper6.MarkWorld.partOn true v)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have e : undoPowAt p (n + 1) = undoAt p ++ undoPowAt p n := by
      simp [undoPowAt, List.replicate_succ, List.flatten_cons]
    rw [e, APFSib.Holonomy.runThrough_append,
      at_every_place_under_the_tube_form_its_undoing_word_multiplies_the_part_with_the_axis_by_two_minus_or_plus_i]
    have h0 : onlyAt p (APFPaper6.MarkWorld.partOn true v) p = APFPaper6.MarkWorld.partOn true v := by
      simp [onlyAt]
    have hpp : APFPaper6.MarkWorld.partOn true (APFPaper6.MarkWorld.partOn true v) =
        APFPaper6.MarkWorld.partOn true v := by simp [APFPaper6.MarkWorld.partOn]
    have h1 := ih (mulBy 2 (-turnSign p) (APFPaper6.MarkWorld.partOn true v))
    rw [partOn_true_mulBy_partOn_true] at h1
    rw [h0, hpp, h1, Function.iterate_succ_apply]

open Complex in
/-- The undoing word's number is the conjugate of the loop word's: on the plane of the part, with the ledger's
real form Re(conj x y), it is the adjoint, and the two make five. -/
theorem the_undoing_number_is_the_adjoint_of_the_loop_number (p : V3) (x y : ℂ) :
    ((starRingEnd ℂ) (((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) * x) * y).re =
      ((starRingEnd ℂ) x * (((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) * y)).re ∧
    ((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) * ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) = 5 := by
  rcases turnSign_cases p with h | h <;> rw [h] <;> constructor <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring_nf <;> simp [I_sq] <;> ring

open Complex in
/-- The integer counts at every place: for every whole number m, positive, nought or negative, some word of one way
multiplies the part with the axis by five to the size of m times the m-th power of the place's turn u (the
three-four-five turn or its conjugate), the loop word for m at least nought and the undoing word below. -/
theorem at_every_place_every_integer_count_of_the_turn_is_a_word (p : V3) (m : ℤ) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ l : List OneStep, ∀ v : Num4,
      APFSib.Place.cpart (runThrough tubeFormLinks l (onlyAt p (APFPaper6.MarkWorld.partOn true v)) p) 0 =
        (5 : ℂ) ^ m.natAbs * u ^ m * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0 := by
  intro u
  have hu : ‖u‖ = 1 := by
    have := (APFSib.TubeLoops.the_turn_of_a_place_is_on_the_circle_and_its_whole_number_counts_come_near_every_turn p).1
    simpa [u] using this 1
  have hsq : ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ 2 = 5 * u := two_plus_sign_i_squared p
  have hsq' : ((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) ^ 2 = 5 * (starRingEnd ℂ) u := by
    have e : ((2 : ℂ) + ((-turnSign p : ℤ) : ℂ) * I) = (starRingEnd ℂ) ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) := by
      simp [map_add, map_mul, Complex.conj_I, map_ofNat]
    rw [e, ← map_pow, hsq, map_mul]; simp [map_ofNat]
  have hinv : (starRingEnd ℂ) u = u⁻¹ := by
    have hne : u ≠ 0 := by intro h0; rw [h0] at hu; simp at hu
    have : u * (starRingEnd ℂ) u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    exact (eq_inv_of_mul_eq_one_right this)
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    refine ⟨wordPowAt p (2 * n), fun v => ?_⟩
    rw [at_every_place_the_loop_word_n_times_over_multiplies_n_times]
    simp only [onlyAt, if_true]
    rw [the_first_part_after_n_times_mulBy, pow_mul]
    push_cast
    rw [hsq, mul_pow]
    simp
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (le_of_lt hm)
    subst hn
    refine ⟨undoPowAt p (2 * n), fun v => ?_⟩
    rw [at_every_place_the_undoing_word_n_times_over_multiplies_n_times]
    simp only [onlyAt, if_true]
    rw [the_first_part_after_n_times_mulBy, pow_mul]
    have hsq'' : ((2 : ℂ) + -((turnSign p : ℤ) : ℂ) * I) ^ 2 = 5 * (starRingEnd ℂ) u := by
      have h := hsq'; push_cast at h; exact h
    push_cast
    rw [hsq'', mul_pow, hinv]
    simp [zpow_neg, inv_pow]

end APFSib.TubeUndo
