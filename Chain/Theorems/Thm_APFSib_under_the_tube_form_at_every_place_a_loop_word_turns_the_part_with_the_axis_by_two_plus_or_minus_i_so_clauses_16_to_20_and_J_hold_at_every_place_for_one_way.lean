/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_under_the_tube_form_at_every_place_a_loop_word_turns_the_part_with_the_axis_by_two_plus_or_minus_i_so_clauses_16_to_20_and_J_hold_at_every_place_for_one_way
title: The one-way part of Amendment C's step 2. Under the tube form, every place has a loop word of one way that multiplies the part with the axis there by 2 + i or 2 - i and leaves nought elsewhere; twice n times over it acts by five to the n times the n-th count of the three-four-five turn or of its conjugate. So at every place K3's clause 18 holds to any fineness, J is in the real algebra of the place's word, clause 16 holds near the identity to first order, clause 17 holds in matrix form, and clauses 19 and 20 hold
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 14:58 Pacific: "Proceed : this is his plan", of the builder's
 split in his MSG_085 (14:55): this seat types the one-way part at the tube form, a loop word per class. The
 builder's pass 249 (the tube form, moved words, every place read as its class, the theorem that the tube form
 read from places moved by an even step has its own loop counts) and pass 240 (links with the same loop counts
 are one turn apart). Pass 245's runThrough_turned. This seat's files of 13:10 (clause 18 at the single link) and
 13:39 (the matrix of a complex number, clauses 16, 17, 19 and 20 at the single link), and its correction and
 script of 14:33.
status: Theorems about the SUPPLIED world of record under the tube form, one way. No declared input is used.
 Nothing is derived from the inputs.
statement: in words.
 1. Six ticks from a number held at (1, -1, 1), (1, 0, 0), (1, 2, 1) and (1, 1, 0), each at four places, are
    written out; so are nine ticks to the part with the axis at four places, and three ticks between four pairs
    of places.
 2. Each class's loop word, run on any field, leaves the field held at the class's place alone, whose part with
    the axis is 2 - i (classes (0, 0) and (1, 1)) or 2 + i (classes (1, 0) and (0, 1)) times the part with the
    axis there before, and whose other part is nought.
 3. A turn at each place passes through a making and a multiplication of both parts.
 4. At every place: the loop word of the place's class, with its makings moved to the place, run on any field,
    leaves the field held at the place alone with 2 + sign times i times the part with the axis, the sign being
    minus one where the place's first two coordinates have the same parity and one where they differ. So the
    loop word n times over multiplies n times.
 5. 2 + i squared is five times the three-four-five turn z; 2 - i squared is five times its conjugate. So a
    place's word twice n times over multiplies the part with the axis by five to the n times u to the n, with u
    that place's turn, z or its conjugate.
 6. Clause 18 at every place: each u to the n is on the circle, for every turn and every fineness some whole
    number n has u to the n nearer that turn than the fineness, and distinct n give distinct turns.
 7. J at every place: the quarter turn is in the real algebra of the matrix of any complex number that is not
    real, and in particular of the matrix by which the place's loop word acts on the plane of the part.
 8. Clause 16 at every place: for every fineness up to one some whole number n has u to the n equal to exp(t i),
    with t not nought and smaller in size than the fineness, and exp(t i) is one plus t i up to t squared.
 9. Clause 17 at every place, in matrix form: for every rotation and every fineness some n has every entry of the
    matrix of u to the n nearer the rotation's than the fineness, and the word twice n times over acts on the
    plane by five to the n times that matrix.
 10. The theorem of record joins 4, 5, 6, 7 and clauses 19 and 20 (every turn's matrix commutes with the quarter
     turn and with every rotation, from the file of 13:39).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ALoopWordForEachClassOfPlaceUnderTheTubeForm
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror
import Theorems.Thm_APFSib_the_loop_word_tied_in_four_loops_and_seven_are_twenty_four_quarter_turns_its_sign_follows_the_link_a_second_loop_word_undoes_it_and_clauses_16_17_19_and_20_hold_on_the_worlds_word

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix

namespace APFSib.TubeLoops

theorem six_ticks_from_1_m1_1_at_m1_m1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 1⟩ v) ⟨-1, -1, -1⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_m1_1_at_m1_1_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 1⟩ v) ⟨-1, 1, -1⟩ = ⟨0, 0, v.x + v.y, -v.r + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_m1_1_at_m1_m1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 1⟩ v) ⟨-1, -1, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_m1_1_at_m1_1_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, -1, 1⟩ v) ⟨-1, 1, 1⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_m1_m2_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, -2⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_0_0_at_m1_0_m2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, -2⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_m1_m2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, -2, 0⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_0_0_at_m1_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 0, 0⟩ v) ⟨-1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_2_1_at_m1_0_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, 1⟩ v) ⟨-1, 0, -1⟩ = ⟨0, 0, v.x - v.y, -v.r - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_2_1_at_m1_2_m1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, 1⟩ v) ⟨-1, 2, -1⟩ = ⟨0, 0, -v.r - v.x - v.y - v.z, v.r - v.x + v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_2_1_at_m1_0_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, 1⟩ v) ⟨-1, 0, 1⟩ = ⟨0, 0, -2 * v.r - 2 * v.z, -2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_2_1_at_m1_2_1 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 2, 1⟩ v) ⟨-1, 2, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_1_0_at_m1_1_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_ticks_from_1_1_0_at_m1_3_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, 0⟩ = ⟨0, 0, 2 * v.r - 2 * v.z, 2 * v.x + 2 * v.y⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_1_0_at_m1_1_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 1, 2⟩ = ⟨0, 0, v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_ticks_from_1_1_0_at_m1_3_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨1, 1, 0⟩ v) ⟨-1, 3, 2⟩ = ⟨0, 0, -v.x - v.y, v.r - v.z⟩ := by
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
  rw [six_ticks_from_1_0_0_at_m1_m2_m2, six_ticks_from_1_0_0_at_m1_0_m2, six_ticks_from_1_0_0_at_m1_m2_0,
    six_ticks_from_1_0_0_at_m1_0_0]
  simp only [iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem nine_from_1_1_0_at_0_2_1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 1, 0⟩ v)
      ⟨0, 2, 1⟩) = ⟨2 * v.r + v.x - v.y - 2 * v.z, -v.r + 2 * v.x + 2 * v.y - v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_ticks_from_1_1_0_at_m1_1_0, six_ticks_from_1_1_0_at_m1_3_0, six_ticks_from_1_1_0_at_m1_1_2,
    six_ticks_from_1_1_0_at_m1_3_2]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem nine_from_1_m1_1_at_0_0_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, -1, 1⟩ v)
      ⟨0, 0, 0⟩) = ⟨-v.r + 2 * v.x + 2 * v.y - v.z, -2 * v.r - v.x + v.y + 2 * v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_ticks_from_1_m1_1_at_m1_m1_m1, six_ticks_from_1_m1_1_at_m1_1_m1, six_ticks_from_1_m1_1_at_m1_m1_1,
    six_ticks_from_1_m1_1_at_m1_1_1]
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem nine_from_1_2_1_at_0_1_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨1, 2, 1⟩ v)
      ⟨0, 1, 0⟩) = ⟨2 * v.r - v.x - v.y + 2 * v.z, v.r + 2 * v.x - 2 * v.y - v.z, 0, 0⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_ticks_from_1_2_1_at_m1_0_m1, six_ticks_from_1_2_1_at_m1_2_m1, six_ticks_from_1_2_1_at_m1_0_1,
    six_ticks_from_1_2_1_at_m1_2_1]
  simp only [iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem three_from_0_0_0_at_1_m1_1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 0, 0⟩ v) ⟨1, -1, 1⟩) =
      ⟨-v.x + v.y, v.r + v.z, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp
  ring

theorem three_from_0_m1_m1_at_1_0_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, -1, -1⟩ v) ⟨1, 0, 0⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem three_from_0_1_0_at_1_2_1 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 1, 0⟩ v) ⟨1, 2, 1⟩) =
      ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one,
    trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem three_from_0_2_1_at_1_1_0 (v : Num4) :
    APFPaper6.MarkWorld.partOn true (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨0, 2, 1⟩ v) ⟨1, 1, 0⟩) =
      ⟨v.r + v.z, v.x - v.y, 0, 0⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp


theorem runThrough_shapeA (L : APFOne.Quarter.LinksQ) (c m : V3) (ψ : V3 → Num4) :
    runThrough L (shapeA c m) ψ = onlyAt c (APFPaper6.MarkWorld.partOn true (runThrough L APFSib.Holonomy.threeTicks
      (onlyAt m (APFPaper6.MarkWorld.partOn true (runThrough L APFSib.Holonomy.nineTicks
        (onlyAt c (APFPaper6.MarkWorld.partOn true (ψ c))) m))) c)) := by
  simp only [shapeA, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem runThrough_shapeB (L : APFOne.Quarter.LinksQ) (c m : V3) (ψ : V3 → Num4) :
    runThrough L (shapeB c m) ψ = onlyAt c (APFPaper6.MarkWorld.partOn true (runThrough L APFSib.Holonomy.nineTicks
      (onlyAt m (APFPaper6.MarkWorld.partOn true (runThrough L APFSib.Holonomy.threeTicks
        (onlyAt c (APFPaper6.MarkWorld.partOn true (ψ c))) m))) c)) := by
  simp only [shapeB, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making]

theorem the_loop_word_of_the_class_nought_nought_multiplies_the_part_with_the_axis_by_two_minus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks word00 ψ =
      onlyAt ⟨0, 0, 0⟩ (mulBy 2 (-1) (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 0, 0⟩))) := by
  rw [word00, runThrough_shapeB, three_from_0_0_0_at_1_m1_1, nine_from_1_m1_1_at_0_0_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem the_loop_word_of_the_class_one_nought_multiplies_the_part_with_the_axis_by_two_plus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks word10 ψ =
      onlyAt ⟨1, 0, 0⟩ (mulBy 2 1 (APFPaper6.MarkWorld.partOn true (ψ ⟨1, 0, 0⟩))) := by
  rw [word10, runThrough_shapeA, nine_from_1_0_0_at_0_m1_m1, three_from_0_m1_m1_at_1_0_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem the_loop_word_of_the_class_nought_one_multiplies_the_part_with_the_axis_by_two_plus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks word01 ψ =
      onlyAt ⟨0, 1, 0⟩ (mulBy 2 1 (APFPaper6.MarkWorld.partOn true (ψ ⟨0, 1, 0⟩))) := by
  rw [word01, runThrough_shapeB, three_from_0_1_0_at_1_2_1, nine_from_1_2_1_at_0_1_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem the_loop_word_of_the_class_one_one_multiplies_the_part_with_the_axis_by_two_minus_i
    (ψ : V3 → Num4) : runThrough tubeFormLinks word11 ψ =
      onlyAt ⟨1, 1, 0⟩ (mulBy 2 (-1) (APFPaper6.MarkWorld.partOn true (ψ ⟨1, 1, 0⟩))) := by
  rw [word11, runThrough_shapeA, nine_from_1_1_0_at_0_2_1, three_from_0_2_1_at_1_1_0]
  congr 1
  simp only [mulBy, APFPaper6.MarkWorld.partOn]
  ext <;> simp


theorem mulBy_iTurn (a b : ℤ) (q : Num4) : mulBy a b (iTurn q) = iTurn (mulBy a b q) := by
  simp only [iTurn_apply, mulBy]
  ext <;> simp <;> ring

theorem partOn_iTurn (s : Bool) (q : Num4) :
    APFPaper6.MarkWorld.partOn s (iTurn q) = iTurn (APFPaper6.MarkWorld.partOn s q) := by
  cases s <;> simp [iTurn_apply, APFPaper6.MarkWorld.partOn]

theorem commutes_with_iPow (f : Num4 → Num4) (hf : ∀ q, f (iTurn q) = iTurn (f q)) (n : ZMod 4) (q : Num4) :
    f (iPow n q) = iPow n (f q) :=
  (Function.Commute.iterate_right (f := f) (g := iTurn) hf n.val) q

theorem a_turn_passes_through_the_making_and_the_multiplication (a b : ℤ) (n : ZMod 4) (q : Num4) :
    iPow n (mulBy a b (APFPaper6.MarkWorld.partOn true (iPow (-n) q))) =
      mulBy a b (APFPaper6.MarkWorld.partOn true q) := by
  have h : ∀ r : Num4, mulBy a b (APFPaper6.MarkWorld.partOn true (iTurn r)) =
      iTurn (mulBy a b (APFPaper6.MarkWorld.partOn true r)) := fun r => by
    rw [partOn_iTurn, mulBy_iTurn]
  have e := commutes_with_iPow (fun r => mulBy a b (APFPaper6.MarkWorld.partOn true r)) h n (iPow (-n) q)
  rw [← e, ← iPow_add, add_neg_cancel, iPow_zero]

theorem the_class_word_of_a_places_class_multiplies_the_part_with_the_axis (p : V3) (χ : V3 → Num4) :
    runThrough tubeFormLinks (classWord (classOf p)) χ =
      onlyAt (classOf p) (mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true (χ (classOf p)))) := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · have e : classOf p = ⟨0, 0, 0⟩ := by simp [classOf, hx, hy]
    have es : turnSign p = -1 := by simp [turnSign, hx, hy]
    rw [e, es, show classWord ⟨0, 0, 0⟩ = word00 by simp [classWord]]
    exact the_loop_word_of_the_class_nought_nought_multiplies_the_part_with_the_axis_by_two_minus_i χ
  · have e : classOf p = ⟨0, 1, 0⟩ := by simp [classOf, hx, hy]
    have es : turnSign p = 1 := by simp [turnSign, hx, hy]
    rw [e, es, show classWord ⟨0, 1, 0⟩ = word01 by simp [classWord]]
    exact the_loop_word_of_the_class_nought_one_multiplies_the_part_with_the_axis_by_two_plus_i χ
  · have e : classOf p = ⟨1, 0, 0⟩ := by simp [classOf, hx, hy]
    have es : turnSign p = 1 := by simp [turnSign, hx, hy]
    rw [e, es, show classWord ⟨1, 0, 0⟩ = word10 by simp [classWord]]
    exact the_loop_word_of_the_class_one_nought_multiplies_the_part_with_the_axis_by_two_plus_i χ
  · have e : classOf p = ⟨1, 1, 0⟩ := by simp [classOf, hx, hy]
    have es : turnSign p = -1 := by simp [turnSign, hx, hy]
    rw [e, es, show classWord ⟨1, 1, 0⟩ = word11 by simp [classWord]]
    exact the_loop_word_of_the_class_one_one_multiplies_the_part_with_the_axis_by_two_minus_i χ

theorem at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i
    (p : V3) (ψ : V3 → Num4) :
    runThrough tubeFormLinks (wordAt p) ψ =
      onlyAt p (mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p))) := by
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
  have hw : wordAt p = moveWord a (classWord c) := rfl
  rw [hw]
  conv_lhs => rw [hψ, runThrough_move, ← hg, hψ0', APFOne.Mirror.runThrough_turned,
    the_class_word_of_a_places_class_multiplies_the_part_with_the_axis]
  funext q
  simp only [moveField, turnAtEach, onlyAt]
  by_cases hq : q = p
  · rw [hq, if_pos hca, if_pos rfl, hca]
    have e1 : ψ0 c = ψ p := by simp only [hψ0, hp]
    rw [← hc, e1]
    exact a_turn_passes_through_the_making_and_the_multiplication 2 (turnSign p) (g c) (ψ p)
  · have hne : vsub q a ≠ c := by
      intro h; apply hq; rw [← hp, ← h, APFOne.TubeForm.vadd_vsub]
    rw [if_neg hne, if_neg hq, iPow_zero_num]


theorem partOn_true_mulBy_partOn_true (a b : ℤ) (q : Num4) :
    APFPaper6.MarkWorld.partOn true (mulBy a b (APFPaper6.MarkWorld.partOn true q)) =
      mulBy a b (APFPaper6.MarkWorld.partOn true q) := by
  simp [mulBy, APFPaper6.MarkWorld.partOn]

theorem partOn_true_iterate_mulBy (a b : ℤ) (n : ℕ) (q : Num4) :
    APFPaper6.MarkWorld.partOn true ((mulBy a b)^[n] (APFPaper6.MarkWorld.partOn true q)) =
      (mulBy a b)^[n] (APFPaper6.MarkWorld.partOn true q) := by
  induction n generalizing q with
  | zero => simp [APFPaper6.MarkWorld.partOn]
  | succ n ih => rw [Function.iterate_succ_apply, ← partOn_true_mulBy_partOn_true a b q, ih]

theorem at_every_place_the_loop_word_n_times_over_multiplies_n_times (p : V3) (n : ℕ) (v : Num4) :
    runThrough tubeFormLinks (wordPowAt p n) (onlyAt p (APFPaper6.MarkWorld.partOn true v)) =
      onlyAt p ((mulBy 2 (turnSign p))^[n] (APFPaper6.MarkWorld.partOn true v)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have e : wordPowAt p (n + 1) = wordAt p ++ wordPowAt p n := by
      simp [wordPowAt, List.replicate_succ, List.flatten_cons]
    rw [e, APFSib.Holonomy.runThrough_append,
      at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i]
    have h0 : onlyAt p (APFPaper6.MarkWorld.partOn true v) p = APFPaper6.MarkWorld.partOn true v := by
      simp [onlyAt]
    have hpp : APFPaper6.MarkWorld.partOn true (APFPaper6.MarkWorld.partOn true v) =
        APFPaper6.MarkWorld.partOn true v := by simp [APFPaper6.MarkWorld.partOn]
    have h1 := ih (mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true v))
    rw [partOn_true_mulBy_partOn_true] at h1
    rw [h0, hpp, h1, Function.iterate_succ_apply]

open Complex in
theorem the_first_part_of_mulBy (a b : ℤ) (q : Num4) :
    APFSib.Place.cpart (mulBy a b q) 0 = ((a : ℂ) + (b : ℂ) * I) * APFSib.Place.cpart q 0 := by
  apply Complex.ext
  · simp [APFSib.Place.cpart, mulBy]
  · simp [APFSib.Place.cpart, mulBy]; ring

open Complex in
theorem the_first_part_after_n_times_mulBy (a b : ℤ) (n : ℕ) (q : Num4) :
    APFSib.Place.cpart ((mulBy a b)^[n] q) 0 = ((a : ℂ) + (b : ℂ) * I) ^ n * APFSib.Place.cpart q 0 := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', the_first_part_of_mulBy, ih, pow_succ]
    ring

/-- The turn of a place's loop word twice over, divided by five: the three-four-five turn where the sign is one,
its conjugate where it is minus one. -/
theorem turnSign_cases (p : V3) : turnSign p = 1 ∨ turnSign p = -1 := by
  unfold turnSign; split_ifs <;> simp

open Complex in
theorem two_plus_sign_i_squared (p : V3) :
    ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) ^ 2 =
      5 * (if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z) := by
  rcases turnSign_cases p with h | h
  · rw [h, if_pos rfl]; push_cast
    rw [show (2 : ℂ) + 1 * I = 2 + I by ring]
    exact APFSib.Holonomy.two_plus_i_squared_is_five_times_the_three_four_five_turn
  · rw [h, if_neg (by norm_num)]
    simp only [APFSib.ThreeFourFive.z, map_div₀, map_add, map_ofNat, map_mul, Complex.conj_I]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring


open Complex in
/-- The turn of a place: the three-four-five turn where the sign is one, its conjugate where it is minus one. -/
theorem the_turn_of_a_place_is_on_the_circle_and_its_whole_number_counts_come_near_every_turn (p : V3) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    (∀ n : ℕ, ‖u ^ n‖ = 1) ∧ ∀ (phi eps : ℝ), 0 < eps → ∃ n : ℕ, ‖u ^ n - exp (phi * I)‖ < eps := by
  intro u
  have hz := APFSib.ThreeFourFive.norm_z
  rcases turnSign_cases p with h | h
  · have hu : u = APFSib.ThreeFourFive.z := by simp [u, h]
    rw [hu]
    exact ⟨fun n => by rw [norm_pow, hz, one_pow],
      APFSib.Holonomy.some_whole_number_count_of_the_three_four_five_turn_comes_near_every_turn_at_any_fineness⟩
  · have hu : u = (starRingEnd ℂ) APFSib.ThreeFourFive.z := by simp [u, h]
    rw [hu]
    refine ⟨fun n => by rw [norm_pow, Complex.norm_conj, hz, one_pow], fun phi eps he => ?_⟩
    obtain ⟨n, hn⟩ :=
      APFSib.Holonomy.some_whole_number_count_of_the_three_four_five_turn_comes_near_every_turn_at_any_fineness
        (-phi) eps he
    refine ⟨n, ?_⟩
    have e : (starRingEnd ℂ) APFSib.ThreeFourFive.z ^ n - exp (phi * I) =
        (starRingEnd ℂ) (APFSib.ThreeFourFive.z ^ n - exp (((-phi : ℝ) : ℂ) * I)) := by
      rw [map_sub, map_pow, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal]
    rw [e, Complex.norm_conj]
    exact hn

open Complex in
theorem distinct_whole_number_counts_of_a_places_turn_are_distinct (p : V3) (n m : ℕ) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    u ^ n = u ^ m → n = m := by
  intro u h
  rcases turnSign_cases p with hs | hs
  · have hu : u = APFSib.ThreeFourFive.z := by simp [u, hs]
    rw [hu] at h
    exact APFSib.Holonomy.distinct_whole_number_counts_are_distinct_turns n m h
  · have hu : u = (starRingEnd ℂ) APFSib.ThreeFourFive.z := by simp [u, hs]
    rw [hu, ← map_pow, ← map_pow] at h
    exact APFSib.Holonomy.distinct_whole_number_counts_are_distinct_turns n m ((starRingEnd ℂ).injective h)

open Complex in
/-- K3's clause 18 read to any fineness, at every place under the tube form. -/
theorem k3s_clause_18_at_every_place_under_the_tube_form (p : V3) (phi eps : ℝ) (he : 0 < eps) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ n : ℕ, ‖u ^ n‖ = 1 ∧ ‖u ^ n - exp (phi * I)‖ < eps ∧
      ∀ v : Num4, runThrough tubeFormLinks (wordPowAt p (2 * n)) (onlyAt p (APFPaper6.MarkWorld.partOn true v)) =
          onlyAt p ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) ∧
        APFSib.Place.cpart ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
          (5 : ℂ) ^ n * u ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0 := by
  intro u
  obtain ⟨hunit, hdense⟩ := the_turn_of_a_place_is_on_the_circle_and_its_whole_number_counts_come_near_every_turn p
  obtain ⟨n, hn⟩ := hdense phi eps he
  refine ⟨n, hunit n, hn, fun v => ⟨at_every_place_the_loop_word_n_times_over_multiplies_n_times p (2 * n) v, ?_⟩⟩
  rw [the_first_part_after_n_times_mulBy, pow_mul]
  push_cast
  rw [two_plus_sign_i_squared, mul_pow]

open Complex in
theorem the_quarter_turn_is_in_the_real_algebra_of_any_turn_that_is_not_real (w : ℂ) (hw : w.im ≠ 0) :
    APFSib.Holonomy.cmat I ∈ Algebra.adjoin ℝ {APFSib.Holonomy.cmat w} := by
  have h : APFSib.Holonomy.cmat I = (1 / w.im) •
      (APFSib.Holonomy.cmat w - w.re • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [APFSib.Holonomy.cmat, hw]
  rw [h]
  have hA : APFSib.Holonomy.cmat w ∈ Algebra.adjoin ℝ {APFSib.Holonomy.cmat w} := Algebra.subset_adjoin rfl
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ hA (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) _

open Complex in
/-- J at every place: the loop word of a place acts on the plane of the part with the axis by the matrix of
2 + i or 2 - i, and the quarter turn is in the real algebra that matrix generates. -/
theorem at_every_place_the_quarter_turn_is_in_the_real_algebra_of_its_loop_word (p : V3) (q : Num4) :
    APFSib.Holonomy.planeOf (mulBy 2 (turnSign p) q) =
        APFSib.Holonomy.cmat ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I) *ᵥ APFSib.Holonomy.planeOf q ∧
      APFSib.Holonomy.cmat I ∈ Algebra.adjoin ℝ {APFSib.Holonomy.cmat ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I)} := by
  refine ⟨?_, the_quarter_turn_is_in_the_real_algebra_of_any_turn_that_is_not_real _ ?_⟩
  · rw [APFSib.Holonomy.planeOf_eq, APFSib.Holonomy.planeOf_eq, the_first_part_of_mulBy,
      APFSib.Holonomy.cmat_mulVec]
    push_cast; rfl
  · rcases turnSign_cases p with h | h <;> simp [h]


open Complex in
theorem conj_exp_real_mul_I (t : ℝ) : (starRingEnd ℂ) (exp (t * I)) = exp (((-t : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

open Complex in
theorem the_first_order_bound_holds_the_other_way (t : ℝ) (h : ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2) :
    ‖exp (((-t : ℝ) : ℂ) * I) - 1 - ((-t : ℝ) : ℂ) * I‖ ≤ (-t) ^ 2 := by
  have e : exp (((-t : ℝ) : ℂ) * I) - 1 - ((-t : ℝ) : ℂ) * I = (starRingEnd ℂ) (exp (t * I) - 1 - t * I) := by
    rw [map_sub, map_sub, conj_exp_real_mul_I, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, Complex.norm_conj, neg_sq]
  exact h

open Complex in
theorem zpow_neg_z_is_the_conjugate (m : ℤ) :
    APFSib.ThreeFourFive.z ^ (-m) = (starRingEnd ℂ) (APFSib.ThreeFourFive.z ^ m) := by
  have hu : ‖APFSib.ThreeFourFive.z ^ m‖ = 1 := by rw [norm_zpow, APFSib.ThreeFourFive.norm_z, one_zpow]
  have hn : Complex.normSq (APFSib.ThreeFourFive.z ^ m) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [zpow_neg, Complex.inv_def, hn]
  simp

open Complex in
/-- Clause 16 at every place under the tube form: near the identity some whole-number count of the place's turn
is exp(t i), with t not nought and as small as wanted, one plus t times the quarter turn to first order, and the
place's loop word twice that many times over acts by five to that power times it. -/
theorem k3s_clause_16_at_every_place_under_the_tube_form (p : V3) (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ (n : ℕ) (t : ℝ), 0 < |t| ∧ |t| < eps ∧ u ^ n = exp (t * I) ∧ ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 ∧
      ∀ v : Num4, APFSib.Place.cpart ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
        (5 : ℂ) ^ n * u ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0 := by
  intro u
  have hrun : ∀ (n : ℕ) (v : Num4),
      APFSib.Place.cpart ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
        (5 : ℂ) ^ n * u ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0 := by
    intro n v
    rw [the_first_part_after_n_times_mulBy, pow_mul]
    push_cast
    rw [two_plus_sign_i_squared, mul_pow]
  obtain ⟨m, t, ht0, hte, hm, hfirst⟩ :=
    APFSib.Circle.near_the_identity_the_counts_are_i_times_a_small_angle_to_first_order eps he he1
  have hfirst' : ‖exp (t * I) - 1 - t * I‖ ≤ t ^ 2 := by rw [← hm]; exact hfirst
  have habs : |t| = t := abs_of_pos ht0
  have habs' : |(-t)| = t := by rw [abs_neg, habs]
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg m
  · rcases turnSign_cases p with hs | hs
    · have hu : u = APFSib.ThreeFourFive.z := by simp [u, hs]
      refine ⟨k, t, by rw [habs]; exact ht0, by rw [habs]; exact hte, ?_, hfirst', hrun k⟩
      rw [hu, ← zpow_natCast, ← hk, hm]
    · have hu : u = (starRingEnd ℂ) APFSib.ThreeFourFive.z := by simp [u, hs]
      refine ⟨k, -t, by rw [habs']; exact ht0, by rw [habs']; exact hte, ?_,
        the_first_order_bound_holds_the_other_way t hfirst', hrun k⟩
      rw [hu, ← map_pow, ← zpow_natCast, ← hk, hm, conj_exp_real_mul_I]
  · rcases turnSign_cases p with hs | hs
    · have hu : u = APFSib.ThreeFourFive.z := by simp [u, hs]
      refine ⟨k, -t, by rw [habs']; exact ht0, by rw [habs']; exact hte, ?_,
        the_first_order_bound_holds_the_other_way t hfirst', hrun k⟩
      rw [hu, ← zpow_natCast, show (k : ℤ) = -m by omega, zpow_neg_z_is_the_conjugate, hm, conj_exp_real_mul_I]
    · have hu : u = (starRingEnd ℂ) APFSib.ThreeFourFive.z := by simp [u, hs]
      refine ⟨k, t, by rw [habs]; exact ht0, by rw [habs]; exact hte, ?_, hfirst', hrun k⟩
      rw [hu, ← map_pow, ← zpow_natCast, show (k : ℤ) = -m by omega, zpow_neg_z_is_the_conjugate,
        Complex.conj_conj, hm]

open Complex in
/-- Clause 17 at every place under the tube form, in matrix form. -/
theorem k3s_clause_17_at_every_place_under_the_tube_form (p : V3) (phi eps : ℝ) (he : 0 < eps) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    ∃ n : ℕ, (∀ i j, |APFSib.Holonomy.cmat (u ^ n) i j - APFSib.Holonomy.cmat (exp (phi * I)) i j| < eps) ∧
      ∀ v : Num4, APFSib.Holonomy.planeOf ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) =
        ((5 : ℝ) ^ n • APFSib.Holonomy.cmat (u ^ n)) *ᵥ APFSib.Holonomy.planeOf (APFPaper6.MarkWorld.partOn true v) := by
  intro u
  obtain ⟨n, -, hn, hrun⟩ := k3s_clause_18_at_every_place_under_the_tube_form p phi eps he
  refine ⟨n, fun i j => ?_, fun v => ?_⟩
  · have hre := Complex.abs_re_le_norm (u ^ n - exp (phi * I))
    have him := Complex.abs_im_le_norm (u ^ n - exp (phi * I))
    simp only [Complex.sub_re, Complex.sub_im] at hre him
    fin_cases i <;> fin_cases j <;> simp [APFSib.Holonomy.cmat] at hre him ⊢
    all_goals first
      | linarith
      | (rw [show ∀ a b : ℝ, -a + b = -(a - b) from fun a b => by ring, abs_neg]; linarith)
  · have h := (hrun v).2
    exact APFSib.Holonomy.the_action_of_a_run_on_the_plane_is_a_positive_multiple_of_the_matrix_of_its_turn
      ((5 : ℝ) ^ n) (u ^ n) _ _ (by rw [h]; push_cast; ring)


open Complex in
/-- The one-way part of Amendment C's step 2 at the tube form, at every place. -/
theorem the_one_way_part_of_step_2_at_every_place_under_the_tube_form (p : V3) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    -- the place's loop word multiplies the part with the axis at the place by 2 ± i and leaves nought elsewhere
    (∀ ψ : V3 → Num4, runThrough tubeFormLinks (wordAt p) ψ =
      onlyAt p (mulBy 2 (turnSign p) (APFPaper6.MarkWorld.partOn true (ψ p)))) ∧
    -- twice n times over, by five to the n times u to the n
    (∀ (n : ℕ) (v : Num4), runThrough tubeFormLinks (wordPowAt p (2 * n)) (onlyAt p (APFPaper6.MarkWorld.partOn true v)) =
        onlyAt p ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) ∧
      APFSib.Place.cpart ((mulBy 2 (turnSign p))^[2 * n] (APFPaper6.MarkWorld.partOn true v)) 0 =
        (5 : ℂ) ^ n * u ^ n * APFSib.Place.cpart (APFPaper6.MarkWorld.partOn true v) 0) ∧
    -- clause 18: each count on the circle, some count nearer any turn than any fineness, distinct counts distinct
    (∀ n : ℕ, ‖u ^ n‖ = 1) ∧
    (∀ (phi eps : ℝ), 0 < eps → ∃ n : ℕ, ‖u ^ n - exp (phi * I)‖ < eps) ∧
    (∀ n m : ℕ, u ^ n = u ^ m → n = m) ∧
    -- J: the quarter turn is in the real algebra of the place's loop word on the plane of the part
    APFSib.Holonomy.cmat I ∈ Algebra.adjoin ℝ {APFSib.Holonomy.cmat ((2 : ℂ) + ((turnSign p : ℤ) : ℂ) * I)} ∧
    -- clauses 19 and 20: every turn's matrix commutes with the quarter turn and with every rotation
    (∀ w c : ℂ, APFSib.Holonomy.cmat w * APFSib.Holonomy.cmat I = APFSib.Holonomy.cmat I * APFSib.Holonomy.cmat w ∧
      APFSib.Holonomy.cmat w * APFSib.Holonomy.cmat c = APFSib.Holonomy.cmat c * APFSib.Holonomy.cmat w) := by
  intro u
  obtain ⟨hunit, hdense⟩ := the_turn_of_a_place_is_on_the_circle_and_its_whole_number_counts_come_near_every_turn p
  refine ⟨at_every_place_under_the_tube_form_its_loop_word_multiplies_the_part_with_the_axis_by_two_plus_or_minus_i p,
    fun n v => ⟨at_every_place_the_loop_word_n_times_over_multiplies_n_times p (2 * n) v, ?_⟩, hunit, hdense,
    distinct_whole_number_counts_of_a_places_turn_are_distinct p,
    (at_every_place_the_quarter_turn_is_in_the_real_algebra_of_its_loop_word p ⟨0, 0, 0, 0⟩).2,
    APFSib.Holonomy.clauses_19_and_20_on_the_worlds_word⟩
  rw [the_first_part_after_n_times_mulBy, pow_mul]
  push_cast
  rw [two_plus_sign_i_squared, mul_pow]

end APFSib.TubeLoops
