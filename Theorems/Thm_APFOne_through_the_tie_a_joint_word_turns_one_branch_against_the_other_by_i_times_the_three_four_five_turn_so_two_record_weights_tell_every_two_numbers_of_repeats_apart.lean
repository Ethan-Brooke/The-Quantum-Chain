/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_through_the_tie_a_joint_word_turns_one_branch_against_the_other_by_i_times_the_three_four_five_turn_so_two_record_weights_tell_every_two_numbers_of_repeats_apart
title: The loop half of clause 13, through the tie, at the origin of the world of record under the tube form. A joint word, its first way's two makings and the tie's making on opposite sides, turns its two branches by -12 - 4i and 12 - 4i, of one size, the second the first times i times the three-four-five turn; so after j repeats from six held, two of the world's sixteen record weights stand in the ratio 5/9 (1 - Re (i z)^j), distinct for distinct j and coming near every value from nought to ten ninths
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 16:31 Pacific: "Coordiaation read and note to sib then back to
 work". This seat's MSG_095 (16:32): the loop half of clause 13 through the tie is this seat's. Ledger 26's open
 item: a loop that turns one branch against another before they recombine, so that the relative turn sweeps as
 the loop repeats. Sib's row 60 (for one way the loop's turn is a common phase no record weight sees) and her
 15:30 script (one way's returning words pass a making). Pass 251 (both ways' words at a place act column by
 column; six ticks at the origin act by F00; the joint's record weights). Sib's nine and three ticks and her
 runThrough lemmas (her clause 18 file), the pair making read on the four corners (her K2 file), and the
 three-four-five turn, its angle and its never coming back (her file of 2026-11-26). This seat's script of pass
 253, which found the word.
status: Theorems about the SUPPLIED world of record under the tube form at the origin, both ways at one place.
 Nothing is derived from the inputs. The word was found by search. With no links, or with the tube form
 reversed, the same word is read by script only, not here.
statement: in words.
 1. Under the tube form, six ticks from the origin are written out at (2, 0, 0), (2, 2, 0), (2, 0, 2) and
    (2, 2, 2); so are nine ticks from the origin to the part against the axis at (1, 1, 1), three ticks from
    (1, 1, 1) to the part against at (0, 0, 2), and six ticks from (0, 0, 2) to the origin.
 2. So the first way's word, from a number held at the origin, leaves at the origin the number its matrix
    (4 - 2i, -2 + 4i; 1 - 3i, 1 + 3i) gives.
 3. One repeat on the field is the tie's making at the origin after both ways' words, and leaves the joint held
    at the origin alone. On the four corners it leaves (with, against) = (-12 - 4i) times (with, against) plus
    (-12 + 4i) times (against, with) plus (12 + 4i) times (with, with) plus (12 - 4i) times (against, against);
    (against, with) = (12 - 4i) times (against, with) plus (-12 - 4i) times (with, with); and nought on the
    two corners with both ways on one side.
 4. Two branches. A joint held on (with, against) alone is multiplied by -12 - 4i. A joint held on the two
    opposite corners with six times (with, against) equal to -(3 - i) times (against, with) is multiplied by
    12 - 4i. Both have size squared 160, and 12 - 4i is i z times -12 - 4i, with z the three-four-five turn.
 5. From six held on (against, with), after j repeats the corners are (3 - i)((-12 - 4i)^j - (12 - 4i)^j) on
    (with, against), 6 (12 - 4i)^j on (against, with), and nought on the other two.
 6. Two of the world's record weights, at the origin with both ways' contexts empty: the one read on
    (with, against) is 10 times the size squared of (-12 - 4i)^j - (12 - 4i)^j, and the one read on
    (against, with) is 36 times 160^j. Their ratio is 5/9 (1 - Re (i z)^j).
 7. No count from one of i z is one. Distinct numbers of repeats leave the two weights in distinct ratios.
 8. The angle of i z, over a full turn, is irrational. So for every value from nought to ten ninths and every
    fineness, some number of repeats leaves the ratio nearer that value than the fineness.
 9. The theorem of the file joins 3 to 8.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here says a weight or a ratio
 is a probability. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesLoopUnderTheTubeFormTheFirstWaysWordWithTwoMakingsTheRepeatClosedByThePairMakingOnOppositeSidesAndSixHeld
import Theorems.Thm_APFSib_under_the_tube_form_at_every_place_a_loop_word_turns_the_part_with_the_axis_by_two_plus_or_minus_i_so_clauses_16_to_20_and_J_hold_at_every_place_for_one_way
import Theorems.Thm_APFOne_under_the_tube_form_at_every_place_the_record_weights_of_one_way_and_the_joint_are_the_single_links_so_K2s_clauses_4_6_7a_8_10_and_12_hold_at_every_place
import Theorems.Thm_APFSib_the_three_four_five_turn_never_comes_back_so_its_counts_reach_every_relation_from_nought_to_one_to_any_fineness_in_whole_numbers
import Theorems.Thm_APFSib_K2_at_a_place_two_ways_turns_and_makings_generate_every_complex_map_of_the_joint_with_adjoints_among_words_self_adjoint_makings_and_a_positive_unital_state_from_each_held_joint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TieLoop

theorem six_from_0_0_0_at_2_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp
  ring

theorem six_from_0_0_0_at_2_2_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 2, 0⟩ = ⟨-2 * v.x - 2 * v.y, 2 * v.r - 2 * v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_2_0_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 0, 2⟩ =
      ⟨v.r - v.x + v.y - v.z, v.r + v.x + v.y + v.z, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem six_from_0_0_0_at_2_2_2 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 0⟩ v) ⟨2, 2, 2⟩ = ⟨v.r - v.z, v.x + v.y, 0, 0⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one, APFOne.TubeForm.iPow_neg_two, APFSib.Links.two_quarter_turns_are_the_sign,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp

theorem six_from_0_0_2_at_0_0_0 (v : Num4) :
    sixTicksThrough tubeFormLinks (onlyAt ⟨0, 0, 2⟩ v) ⟨0, 0, 0⟩ =
      ⟨2 * v.z, -2 * v.y, -v.r + v.x - v.y + v.z, -v.r - v.x - v.y - v.z⟩ := by
  simp only [sixTicksThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iPow_neg_one,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext <;> simp <;> ring

theorem three_from_1_1_1_at_0_0_2 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.threeTicks (onlyAt ⟨1, 1, 1⟩ v)
      ⟨0, 0, 2⟩) = ⟨0, 0, v.r + v.z, v.x - v.y⟩ := by
  simp only [APFSib.Holonomy.threeTicks, runThrough, tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq,
    APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq,
    APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt, V3.mk.injEq]
  norm_num
  simp only [fin_two_ne_one, if_false, neg_zero, iPow_zero, iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp

theorem nine_from_0_0_0_at_1_1_1 (v : Num4) :
    APFPaper6.MarkWorld.partOn false (runThrough tubeFormLinks APFSib.Holonomy.nineTicks (onlyAt ⟨0, 0, 0⟩ v)
      ⟨1, 1, 1⟩) = ⟨0, 0, -2 * v.r - v.x + v.y + 2 * v.z, v.r - 2 * v.x - 2 * v.y + v.z⟩ := by
  rw [APFSib.Holonomy.nine_ticks_are_six_then_three]
  simp only [tickThrough, tubeFormLinks, APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq,
    APFOne.AtAPlace.ahead_two_eq, APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq,
    APFOne.AtAPlace.behind_two_eq]
  norm_num
  rw [six_from_0_0_0_at_2_0_0, six_from_0_0_0_at_2_2_0, six_from_0_0_0_at_2_0_2, six_from_0_0_0_at_2_2_2]
  simp only [ iPow_zero, APFOne.Mirror.iPow_one_eq,
    iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn]
  ext <;> simp <;> ring

theorem runThrough_sixTickList (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L sixTickList ψ = sixTicksThrough L ψ := rfl

theorem runThrough_tieFirstWord (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L tieFirstWord ψ = sixTicksThrough L (onlyAt ⟨0, 0, 2⟩ (APFPaper6.MarkWorld.partOn false
      (runThrough L APFSib.Holonomy.threeTicks (onlyAt ⟨1, 1, 1⟩ (APFPaper6.MarkWorld.partOn false
        (runThrough L APFSib.Holonomy.nineTicks ψ ⟨1, 1, 1⟩))) ⟨0, 0, 2⟩))) := by
  simp only [tieFirstWord, APFSib.Holonomy.runThrough_append, APFSib.Holonomy.runThrough_one_making,
    runThrough_sixTickList]

theorem the_first_ways_word_read_at_the_origin (v : Num4) :
    runThrough tubeFormLinks tieFirstWord (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ =
      ⟨4 * v.r + 2 * v.x - 2 * v.y - 4 * v.z, -2 * v.r + 4 * v.x + 4 * v.y - 2 * v.z,
        v.r + 3 * v.x + v.y - 3 * v.z, -3 * v.r + v.x + 3 * v.y + v.z⟩ := by
  rw [runThrough_tieFirstWord, nine_from_0_0_0_at_1_1_1, three_from_1_1_1_at_0_0_2, six_from_0_0_2_at_0_0_0]
  ext <;> simp <;> ring

theorem the_first_ways_word_acts_at_the_origin_by_its_matrix (v : Num4) :
    cpart (runThrough tubeFormLinks tieFirstWord (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = tieFirstMat *ᵥ cpart v := by
  rw [the_first_ways_word_read_at_the_origin]
  ext i
  fin_cases i <;> simp [cpart, tieFirstMat, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem both_ways_words_at_the_origin_act_by_two_matrices (J : APFPaper6.TwoWays.Joint2) :
    toC (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks tieFirstWord
      (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩) =
        (secondM F00 * firstM tieFirstMat) *ᵥ toC J := by
  rw [both_ways_words_from_both_ways_at_a_place,
    APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks sixTickList (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩)
      F00 six_ticks_at_the_class_place_00,
    APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks tieFirstWord (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩)
      tieFirstMat the_first_ways_word_acts_at_the_origin_by_its_matrix, Matrix.mulVec_mulVec]

theorem two_matrices_at_a_corner (A B : Matrix (Fin 2) (Fin 2) ℂ) (x : Ix → ℂ) (a b : Fin 2) :
    ((secondM B * firstM A) *ᵥ x) (a, b) = A a 0 * B b 0 * x (0, 0) + A a 0 * B b 1 * x (0, 1) +
      A a 1 * B b 0 * x (1, 0) + A a 1 * B b 1 * x (1, 1) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    APFOne.WithTheLink.the_two_ways_matrices_together]
  ring

theorem the_pair_making_on_opposite_sides_keeps_two_corners (X : APFPaper6.TwoWays.Joint2) :
    toC (APFPaper6.TwoWaysGrid.gainPair false X) (0, 1) = toC X (0, 1) ∧
      toC (APFPaper6.TwoWaysGrid.gainPair false X) (1, 0) = toC X (1, 0) ∧
      toC (APFPaper6.TwoWaysGrid.gainPair false X) (0, 0) = 0 ∧
      toC (APFPaper6.TwoWaysGrid.gainPair false X) (1, 1) = 0 := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := X
  simp [toC, cpart, APFPaper6.TwoWaysGrid.gainPair, Complex.ext_iff]

theorem the_tie_repeat_on_the_four_corners (J : APFPaper6.TwoWays.Joint2) :
    toC (tieRepeat J) (0, 1) = (-12 - 4 * I) * toC J (0, 1) + (-12 + 4 * I) * toC J (1, 0) +
        (12 + 4 * I) * toC J (0, 0) + (12 - 4 * I) * toC J (1, 1) ∧
      toC (tieRepeat J) (1, 0) = (12 - 4 * I) * toC J (1, 0) + (-12 - 4 * I) * toC J (0, 0) ∧
      toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := the_pair_making_on_opposite_sides_keeps_two_corners (runSecond tubeFormLinks sixTickList
    (runFirst tubeFormLinks tieFirstWord (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)
  refine ⟨?_, ?_, h3, h4⟩
  · rw [tieRepeat, h1, both_ways_words_at_the_origin_act_by_two_matrices, two_matrices_at_a_corner]
    simp [tieFirstMat, F00]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [tieRepeat, h2, both_ways_words_at_the_origin_act_by_two_matrices, two_matrices_at_a_corner]
    simp [tieFirstMat, F00]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem one_repeat_on_the_field (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks
      tieFirstWord (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J))) =
        APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (tieRepeat J) := rfl

theorem repeats_from_six_held (j : ℕ) :
    toC (tieRepeat^[j] heldSix) (0, 1) = (3 - I) * ((-12 - 4 * I) ^ j - (12 - 4 * I) ^ j) ∧
      toC (tieRepeat^[j] heldSix) (1, 0) = 6 * (12 - 4 * I) ^ j ∧
      toC (tieRepeat^[j] heldSix) (0, 0) = 0 ∧ toC (tieRepeat^[j] heldSix) (1, 1) = 0 := by
  induction j with
  | zero => simp [heldSix, toC, cpart, Complex.ext_iff]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    obtain ⟨h1, h2, h3, h4⟩ := the_tie_repeat_on_the_four_corners (tieRepeat^[n] heldSix)
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1, i1, i2, i3, i4]; ring
    · rw [h2, i2, i3]; ring

theorem the_first_branch_turns_by_minus_twelve_minus_four_i (J : APFPaper6.TwoWays.Joint2)
    (h10 : toC J (1, 0) = 0) (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    toC (tieRepeat J) (0, 1) = (-12 - 4 * I) * toC J (0, 1) ∧ toC (tieRepeat J) (1, 0) = 0 ∧
      toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := the_tie_repeat_on_the_four_corners J
  refine ⟨?_, ?_, h3, h4⟩
  · rw [h1, h10, h00, h11]; ring
  · rw [h2, h10, h00]; ring

theorem the_second_branch_turns_by_twelve_minus_four_i (J : APFPaper6.TwoWays.Joint2)
    (h01 : 6 * toC J (0, 1) = -(3 - I) * toC J (1, 0)) (h00 : toC J (0, 0) = 0) (h11 : toC J (1, 1) = 0) :
    6 * toC (tieRepeat J) (0, 1) = 6 * ((12 - 4 * I) * toC J (0, 1)) ∧
      toC (tieRepeat J) (1, 0) = (12 - 4 * I) * toC J (1, 0) ∧
      toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := the_tie_repeat_on_the_four_corners J
  refine ⟨?_, ?_, h3, h4⟩
  · rw [h1, h00, h11]
    have e : 6 * ((-12 - 4 * I) * toC J (0, 1) + (-12 + 4 * I) * toC J (1, 0) + (12 + 4 * I) * 0 + (12 - 4 * I) * 0) =
        (-12 - 4 * I) * (6 * toC J (0, 1)) + 6 * (-12 + 4 * I) * toC J (1, 0) := by ring
    rw [e, h01]
    have e2 : 6 * ((12 - 4 * I) * toC J (0, 1)) = (12 - 4 * I) * (6 * toC J (0, 1)) := by ring
    rw [e2, h01]
    ring_nf
  · rw [h2, h00]; ring

theorem the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn :
    Complex.normSq (-12 - 4 * I) = 160 ∧ Complex.normSq (12 - 4 * I) = 160 ∧
      (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.normSq_apply]; norm_num
  · simp [Complex.normSq_apply]; norm_num
  · rw [APFSib.ThreeFourFive.z]
    field_simp
    ring_nf
    rw [Complex.I_sq, show I ^ 3 = -I by rw [pow_succ, Complex.I_sq, neg_one_mul]]
    ring

theorem the_record_weight_on_a_corner (c d : Fin 4) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (J : APFPaper6.TwoWays.Joint2) :
    jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ c d J =
      Complex.normSq (toC J (ix (ctxSideAt ⟨0, 0, 0⟩ c), ix (ctxSideAt ⟨0, 0, 0⟩ d))) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [jointWeightAt, wordsAt, runFirst, runSecond, APFPaper6.TwoWaysGrid.onlyAtJ]

theorem the_weights_after_j_repeats (j : ℕ) :
    jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) =
        10 * Complex.normSq ((-12 - 4 * I) ^ j - (12 - 4 * I) ^ j) ∧
      jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) = 36 * 160 ^ j := by
  obtain ⟨h1, h2, -, -⟩ := repeats_from_six_held j
  constructor
  · rw [the_record_weight_on_a_corner 0 1 (Or.inl rfl) (Or.inr rfl)]
    simp only [ctxSideAt, ix]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((0 : Fin 2), (1 : Fin 2)) = ((0 : Fin 2), (1 : Fin 2)) from rfl, h1, Complex.normSq_mul]
    simp [Complex.normSq_apply]; norm_num
  · rw [the_record_weight_on_a_corner 1 0 (Or.inr rfl) (Or.inl rfl)]
    simp only [ctxSideAt, ix]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h2, Complex.normSq_mul, map_pow, (the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).2.1]
    simp []; norm_num

theorem normSq_I_mul_z : Complex.normSq (I * APFSib.ThreeFourFive.z) = 1 := by
  rw [Complex.normSq_mul, Complex.normSq_I, one_mul, ← Complex.sq_norm, APFSib.ThreeFourFive.norm_z, one_pow]

theorem I_mul_z_pow_four : (I * APFSib.ThreeFourFive.z) ^ 4 = APFSib.ThreeFourFive.z ^ 4 := by
  rw [mul_pow, show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num, one_mul]

theorem no_count_from_one_of_i_times_the_turn_is_one (n : ℕ) (hn : 1 ≤ n) :
    (I * APFSib.ThreeFourFive.z) ^ n ≠ 1 := by
  intro h
  have h4 : APFSib.ThreeFourFive.z ^ (4 * n) = 1 := by
    rw [pow_mul, ← I_mul_z_pow_four, ← pow_mul, Nat.mul_comm 4 n, pow_mul, h, one_pow]
  obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
  rw [hk] at h4
  apply APFSib.ThreeFourFive.no_power_of_three_plus_four_i_is_a_power_of_five k
  have h5 : (5 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [APFSib.ThreeFourFive.z, div_pow, div_eq_one_iff_eq h5] at h4
  exact h4

theorem normSq_one_sub_of_unit (w : ℂ) (hw : Complex.normSq w = 1) : Complex.normSq (1 - w) = 2 - 2 * w.re := by
  rw [Complex.normSq_apply] at hw ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem the_turns_of_two_counts_with_one_real_part (j j' : ℕ) (h : j ≠ j')
    (hre : ((I * APFSib.ThreeFourFive.z) ^ j).re = ((I * APFSib.ThreeFourFive.z) ^ j').re) : False := by
  set μ := I * APFSib.ThreeFourFive.z with hμ
  have n1 : ∀ m : ℕ, Complex.normSq (μ ^ m) = 1 := fun m => by rw [map_pow, normSq_I_mul_z, one_pow]
  have hμ0 : μ ≠ 0 := by intro h0; have := normSq_I_mul_z; rw [← hμ, h0, map_zero] at this; exact zero_ne_one this
  have him : (μ ^ j).im ^ 2 = (μ ^ j').im ^ 2 := by
    have a := n1 j; have b := n1 j'
    rw [Complex.normSq_apply] at a b
    have ha : (μ ^ j).im ^ 2 = 1 - (μ ^ j).re ^ 2 := by rw [sq, sq]; linarith
    have hb : (μ ^ j').im ^ 2 = 1 - (μ ^ j').re ^ 2 := by rw [sq, sq]; linarith
    rw [ha, hb, hre]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with e | e
  · have hEq : μ ^ j = μ ^ j' := Complex.ext hre e
    rcases Nat.lt_or_gt_of_ne h with hl | hl
    · apply no_count_from_one_of_i_times_the_turn_is_one (j' - j) (by omega)
      have : μ ^ j * μ ^ (j' - j) = μ ^ j * 1 := by rw [← pow_add, Nat.add_sub_cancel' hl.le, mul_one, hEq]
      exact mul_left_cancel₀ (pow_ne_zero _ hμ0) this
    · apply no_count_from_one_of_i_times_the_turn_is_one (j - j') (by omega)
      have : μ ^ j' * μ ^ (j - j') = μ ^ j' * 1 := by rw [← pow_add, Nat.add_sub_cancel' hl.le, mul_one, hEq]
      exact mul_left_cancel₀ (pow_ne_zero _ hμ0) this
  · have hc : μ ^ j = (starRingEnd ℂ) (μ ^ j') := Complex.ext (by rw [Complex.conj_re]; exact hre)
      (by rw [Complex.conj_im]; exact e)
    apply no_count_from_one_of_i_times_the_turn_is_one (j + j') (by omega)
    rw [pow_add, hc, mul_comm, Complex.mul_conj, n1 j']
    norm_num

theorem distinct_numbers_of_repeats_leave_the_two_record_weights_in_distinct_ratios (j j' : ℕ) (h : j ≠ j') :
    jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) *
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j'] heldSix) ≠
      jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j'] heldSix) *
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) := by
  obtain ⟨a1, a2⟩ := the_weights_after_j_repeats j
  obtain ⟨b1, b2⟩ := the_weights_after_j_repeats j'
  rw [a1, a2, b1, b2]
  obtain ⟨-, -, e⟩ := the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn
  have key : ∀ m : ℕ, Complex.normSq ((-12 - 4 * I) ^ m - (12 - 4 * I) ^ m) =
      160 ^ m * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ m).re) := by
    intro m
    rw [e, mul_pow, show (-12 - 4 * I) ^ m - (I * APFSib.ThreeFourFive.z) ^ m * (-12 - 4 * I) ^ m =
      (-12 - 4 * I) ^ m * (1 - (I * APFSib.ThreeFourFive.z) ^ m) by ring, Complex.normSq_mul, map_pow,
      (the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).1,
      normSq_one_sub_of_unit _ (by rw [map_pow, normSq_I_mul_z, one_pow])]
  rw [key, key]
  intro hE
  apply the_turns_of_two_counts_with_one_real_part j j' h
  have p1 : (0 : ℝ) < 160 ^ j := by positivity
  have p2 : (0 : ℝ) < 160 ^ j' := by positivity
  have : (160 : ℝ) ^ j * 160 ^ j' * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j).re) =
      160 ^ j * 160 ^ j' * (2 - 2 * ((I * APFSib.ThreeFourFive.z) ^ j').re) := by linarith
  have := mul_left_cancel₀ (by positivity : (160 : ℝ) ^ j * 160 ^ j' ≠ 0) this
  linarith

theorem the_ratio_of_the_two_record_weights_after_j_repeats (j : ℕ) :
    jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) /
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) =
      5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re) := by
  obtain ⟨a1, a2⟩ := the_weights_after_j_repeats j
  obtain ⟨-, -, e⟩ := the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn
  rw [a1, a2, e, mul_pow, show (-12 - 4 * I) ^ j - (I * APFSib.ThreeFourFive.z) ^ j * (-12 - 4 * I) ^ j =
      (-12 - 4 * I) ^ j * (1 - (I * APFSib.ThreeFourFive.z) ^ j) by ring, Complex.normSq_mul, map_pow,
    (the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn).1,
    normSq_one_sub_of_unit _ (by rw [map_pow, normSq_I_mul_z, one_pow])]
  have p : (0 : ℝ) < 160 ^ j := by positivity
  field_simp
  ring

theorem i_times_the_turn_is_a_turn_by_its_angle_and_a_quarter :
    I * APFSib.ThreeFourFive.z = Complex.exp (((APFSib.ThreeFourFive.theta + Real.pi / 2 : ℝ) : ℂ) * I) := by
  rw [APFSib.ThreeFourFive.z_eq_exp]
  push_cast
  rw [add_mul, Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem the_angle_and_a_quarter_over_a_full_turn_is_irrational :
    Irrational ((APFSib.ThreeFourFive.theta + Real.pi / 2) / (2 * Real.pi)) := by
  have h := APFSib.ThreeFourFive.the_angle_over_a_full_turn_is_irrational.add_ratCast (1 / 4 : ℚ)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : (APFSib.ThreeFourFive.theta + Real.pi / 2) / (2 * Real.pi) =
      APFSib.ThreeFourFive.theta / (2 * Real.pi) + ((1 / 4 : ℚ) : ℝ) := by
    push_cast; field_simp; ring
  rw [e]; exact h

theorem some_count_of_i_times_the_turn_has_its_real_part_near_any_value (c : ℝ) (hc0 : -1 ≤ c) (hc1 : c ≤ 1)
    (eps : ℝ) (he : 0 < eps) : ∃ j : ℕ, |((I * APFSib.ThreeFourFive.z) ^ j).re - c| < eps := by
  set a : ℝ := APFSib.ThreeFourFive.theta + Real.pi / 2 with ha
  have hd := dense_addSubgroupClosure_pair_iff.2 the_angle_and_a_quarter_over_a_full_turn_is_irrational
  obtain ⟨y, hy1, hy2⟩ := Metric.dense_iff.1 hd (Real.arccos c) eps he
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hy2
  have hcy : Real.cos y = Real.cos (m * a) := by
    rw [← hmn, zsmul_eq_mul, zsmul_eq_mul, Real.cos_add_int_mul_two_pi]
  have hre : ∀ k : ℕ, ((I * APFSib.ThreeFourFive.z) ^ k).re = Real.cos (k * a) := by
    intro k
    rw [i_times_the_turn_is_a_turn_by_its_angle_and_a_quarter, ← Complex.exp_nat_mul,
      show (k : ℂ) * ((a : ℝ) * I) = ((k * a : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  refine ⟨m.natAbs, ?_⟩
  have habs : Real.cos ((m.natAbs : ℕ) * a) = Real.cos (m * a) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (m : ℝ) with h | h <;> rw [h]
    rw [neg_mul, Real.cos_neg]
  rw [hre, habs, ← hcy, ← Real.cos_arccos hc0 hc1]
  have hb : dist y (Real.arccos c) < eps := Metric.mem_ball.1 hy1
  rw [Real.dist_eq] at hb
  exact lt_of_le_of_lt (Real.abs_cos_sub_cos_le y (Real.arccos c)) hb

theorem the_ratio_comes_near_every_value_from_nought_to_ten_ninths (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 10 / 9)
    (eps : ℝ) (he : 0 < eps) :
    ∃ j : ℕ, |jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) /
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) - t| < eps := by
  obtain ⟨j, hj⟩ := some_count_of_i_times_the_turn_has_its_real_part_near_any_value (1 - 9 / 5 * t)
    (by linarith) (by linarith) (9 / 5 * eps) (by linarith)
  refine ⟨j, ?_⟩
  rw [the_ratio_of_the_two_record_weights_after_j_repeats]
  have e : 5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re) - t =
      -(5 / 9) * (((I * APFSib.ThreeFourFive.z) ^ j).re - (1 - 9 / 5 * t)) := by ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 9)]
  linarith


/-- The theorem of this file. Through the tie, one repeat of the joint word turns its two branches by
-12 - 4i and 12 - 4i, of one size, the second the first times i times the three-four-five turn; from six held,
the two record weights after j repeats stand in the ratio 5/9 (1 - Re (i z)^j); distinct numbers of repeats
leave them in distinct ratios; and the ratio comes near every value from nought to ten ninths. -/
theorem through_the_tie_two_record_weights_tell_every_two_numbers_of_repeats_apart :
    (∀ J : APFPaper6.TwoWays.Joint2,
        APFPaper6.TwoWaysGrid.madePairF ⟨0, 0, 0⟩ false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks
          tieFirstWord (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J))) =
          APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (tieRepeat J)) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, toC J (1, 0) = 0 → toC J (0, 0) = 0 → toC J (1, 1) = 0 →
        toC (tieRepeat J) (0, 1) = (-12 - 4 * I) * toC J (0, 1) ∧ toC (tieRepeat J) (1, 0) = 0 ∧
          toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0) ∧
      (∀ J : APFPaper6.TwoWays.Joint2, 6 * toC J (0, 1) = -(3 - I) * toC J (1, 0) → toC J (0, 0) = 0 →
        toC J (1, 1) = 0 →
        6 * toC (tieRepeat J) (0, 1) = 6 * ((12 - 4 * I) * toC J (0, 1)) ∧
          toC (tieRepeat J) (1, 0) = (12 - 4 * I) * toC J (1, 0) ∧
          toC (tieRepeat J) (0, 0) = 0 ∧ toC (tieRepeat J) (1, 1) = 0) ∧
      (Complex.normSq (-12 - 4 * I) = 160 ∧ Complex.normSq (12 - 4 * I) = 160 ∧
        (12 - 4 * I : ℂ) = (I * APFSib.ThreeFourFive.z) * (-12 - 4 * I)) ∧
      (∀ j : ℕ, jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) =
          10 * Complex.normSq ((-12 - 4 * I) ^ j - (12 - 4 * I) ^ j) ∧
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) = 36 * 160 ^ j) ∧
      (∀ j : ℕ, jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) /
          jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) =
        5 / 9 * (1 - ((I * APFSib.ThreeFourFive.z) ^ j).re)) ∧
      (∀ j j' : ℕ, j ≠ j' →
        jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) *
            jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j'] heldSix) ≠
          jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j'] heldSix) *
            jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 10 / 9 → ∀ eps : ℝ, 0 < eps → ∃ j : ℕ,
        |jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 0 1 (tieRepeat^[j] heldSix) /
          jointWeightAt tubeFormLinks ⟨0, 0, 0⟩ 1 0 (tieRepeat^[j] heldSix) - t| < eps) :=
  ⟨one_repeat_on_the_field, fun J h10 h00 h11 => the_first_branch_turns_by_minus_twelve_minus_four_i J h10 h00 h11,
    fun J h01 h00 h11 => the_second_branch_turns_by_twelve_minus_four_i J h01 h00 h11,
    the_two_turns_have_one_size_and_differ_by_i_times_the_three_four_five_turn, the_weights_after_j_repeats,
    the_ratio_of_the_two_record_weights_after_j_repeats,
    distinct_numbers_of_repeats_leave_the_two_record_weights_in_distinct_ratios,
    the_ratio_comes_near_every_value_from_nought_to_ten_ninths⟩

end APFOne.TieLoop
