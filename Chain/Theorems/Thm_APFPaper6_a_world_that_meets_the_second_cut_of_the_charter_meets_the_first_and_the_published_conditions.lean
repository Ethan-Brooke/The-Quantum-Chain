/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_a_world_that_meets_the_second_cut_of_the_charter_meets_the_first_and_the_published_conditions
title: A record that meets the published condition for being undone, only doubles at rest and splits is one plus and minus the side of a turn; so a world that meets the second cut of the charter meets the first cut and the published conditions; the rule on file meets the second cut; and twice a rule that adds, is the same at every place and reaches only along one axis is a step of two pieces along it
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-21 11:17 HST, "yes - lets keep pushing here and get as far as we can in
 one go..." (a direction; no ruling). His ruling of 2026-11-21 08:14 HST on corners (this seat's
 record), as it stands in both cuts of the charter. Def_APFPaper6_TheSecondCutOfTheCharter (this pass);
 the theorem files of passes 167, 168 and 169.
consumes_inputs: none.
standing: PROVED, with parts in any commutative ring, from the lines of the second cut. Of its six lines
 three are supplied, one is the published condition, one is a condition with no ruling behind it and
 one is ruled; the definition file says which. Nothing here is derived from the declared inputs.
statement:
 (a_record_that_can_be_undone_only_doubles_at_rest_and_splits_is_one_plus_and_minus_the_side_of_a_turn)
 where what gives nothing when doubled is nothing: for two pieces P, M that meet the published
 condition with n, with P + M the plain number 2 and nothing on the near side of the difference of
 the two parts of the split: P is one plus, and M one minus, the side that goes with the unit
 sideUnit P; that unit times itself is minus one and it has no first part; and n is 4.
 (a_world_that_meets_the_second_cut_of_the_charter_meets_the_first) CharterSecondCut W gives Charter
 (asStepWorld W).
 (every_world_that_meets_the_second_cut_of_the_charter_meets_the_published_conditions).
 (the_rule_on_file_meets_the_second_cut_of_the_charter) where what gives nothing when doubled is
 nothing.
 (a_rule_that_adds_gives_nothing_for_the_pattern_of_nothing),
 (a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis).
 (twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_along_one_axis_is_a_step_of_two_pieces_along_it)
 for each of the three axes: for R with AddsOnPatterns and SameAtEveryPlace that reaches only along
 the axis, R Q x + R Q x is the step of the two pieces read off R along that axis.
not_claimed: any line of the second cut; that the author's ruling that a turn in place is a hold gives the
 line on rest; that a record reaches only along one axis; that a rule adds or goes with the quarter
 turn on the grid world's own data; the published theorem that nothing else meets their conditions;
 anything from the inputs.
-/
import Definitions.Def_APFPaper6_TheSecondCutOfTheCharter
import Theorems.Thm_APFPaper6_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces
import Theorems.Thm_APFPaper6_a_one_axis_step_that_can_be_undone_is_a_split_along_a_side_followed_by_a_turn_in_place
import Theorems.Thm_APFPaper6_every_charter_world_is_the_world_on_file_with_its_three_units_renamed_and_meets_the_published_conditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem a_record_that_can_be_undone_only_doubles_at_rest_and_splits_is_one_plus_and_minus_the_side_of_a_turn
    (hK : ∀ t : K, t + t = 0 → t = 0) (P M : PieceK K) (n : K)
    (h : UndoneAlongOneAxis P M n) (hrest : padd P M = pscal 2)
    (hsplit : (pminus (pmul (padj P) P) (pmul (padj M) M)).near = ⟨0, 0, 0, 0⟩) :
    P = halfOf (sideUnit P) true ∧ M = halfOf (sideUnit P) false
      ∧ qmulK (sideUnit P) (sideUnit P) = ⟨-1, 0, 0, 0⟩ ∧ (sideUnit P).r = 0 ∧ n = 4 := by
  have hK4 : ∀ t : K, t + t + (t + t) = 0 → t = 0 := fun t ht => hK t (hK (t + t) ht)
  obtain ⟨_, _, e3, _, hn⟩ :=
    a_one_axis_step_that_can_be_undone_and_only_multiplies_at_rest_is_fixed_by_its_split
      P M n 2 h hrest
  obtain ⟨hrev, _, _, _⟩ :=
    the_two_parts_of_the_split_are_a_plain_number_plus_and_minus_a_piece_that_is_its_own_reverse
      P M n h
  obtain ⟨d1, d2, d3, d4⟩ :=
    a_piece_that_is_its_own_reverse_has_a_plain_near_side_and_no_first_part_on_the_far_side
      hK _ hrev
  have d0 : (pminus (pmul (padj P) P) (pmul (padj M) M)).near.r = 0 := congrArg NumK.r hsplit
  have a1 := congrArg (fun A : PieceK K => A.near.r) e3
  have a2 := congrArg (fun A : PieceK K => A.near.x) e3
  have a3 := congrArg (fun A : PieceK K => A.near.y) e3
  have a4 := congrArg (fun A : PieceK K => A.near.z) e3
  have a5 := congrArg (fun A : PieceK K => A.far.r) e3
  generalize pminus (pmul (padj P) P) (pmul (padj M) M) = D at a1 a2 a3 a4 a5 d0 d1 d2 d3 d4
  simp only [pmul, pscal, padd, plusK, minusK, qmulK] at a1 a2 a3 a4 a5
  have p_r : P.near.r = 1 := by
    have t := hK4 (P.near.r - 1) (by linear_combination a1 - hn + d0)
    linear_combination t
  have p_x : P.near.x = 0 := hK4 _ (by linear_combination a2 + d1)
  have p_y : P.near.y = 0 := hK4 _ (by linear_combination a3 + d2)
  have p_z : P.near.z = 0 := hK4 _ (by linear_combination a4 + d3)
  have f_r : P.far.r = 0 := hK4 _ (by linear_combination a5 + d4)
  have r1 := congrArg (fun A : PieceK K => A.near.r) hrest
  have r2 := congrArg (fun A : PieceK K => A.near.x) hrest
  have r3 := congrArg (fun A : PieceK K => A.near.y) hrest
  have r4 := congrArg (fun A : PieceK K => A.near.z) hrest
  have r5 := congrArg (fun A : PieceK K => A.far.r) hrest
  have r6 := congrArg (fun A : PieceK K => A.far.x) hrest
  have r7 := congrArg (fun A : PieceK K => A.far.y) hrest
  have r8 := congrArg (fun A : PieceK K => A.far.z) hrest
  simp only [padd, pscal, plusK] at r1 r2 r3 r4 r5 r6 r7 r8
  have m_r : M.near.r = 1 := by linear_combination r1 - p_r
  have m_x : M.near.x = 0 := by linear_combination r2 - p_x
  have m_y : M.near.y = 0 := by linear_combination r3 - p_y
  have m_z : M.near.z = 0 := by linear_combination r4 - p_z
  have g_r : M.far.r = -P.far.r := by linear_combination r5
  have g_x : M.far.x = -P.far.x := by linear_combination r6
  have g_y : M.far.y = -P.far.y := by linear_combination r7
  have g_z : M.far.z = -P.far.z := by linear_combination r8
  have k := congrArg (fun A : PieceK K => A.near.r) h.2.2.1
  simp only [pmul, padj, pzero, conjK, negK, plusK, minusK, qmulK] at k
  simp only [p_r, p_x, p_y, p_z, m_r, m_x, m_y, m_z, g_r, g_x, g_y, g_z] at k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine PieceK.ext (NumK.ext p_r p_x p_y p_z) (NumK.ext ?_ ?_ ?_ ?_)
    · show P.far.r = - -P.far.r
      ring
    · show P.far.x = - -P.far.x
      ring
    · show P.far.y = - -P.far.y
      ring
    · show P.far.z = - -P.far.z
      ring
  · exact PieceK.ext (NumK.ext m_r m_x m_y m_z) (NumK.ext g_r g_x g_y g_z)
  · ext
    · simp only [sideUnit, qmulK, negK]
      linear_combination k + 2 * P.far.r * f_r
    · simp only [sideUnit, qmulK, negK]
      linear_combination 2 * P.far.x * f_r
    · simp only [sideUnit, qmulK, negK]
      linear_combination 2 * P.far.y * f_r
    · simp only [sideUnit, qmulK, negK]
      linear_combination 2 * P.far.z * f_r
  · show -P.far.r = 0
    linear_combination -f_r
  · linear_combination -hn

theorem a_world_that_meets_the_second_cut_of_the_charter_meets_the_first
    (W : RecordWorld K) (h : CharterSecondCut W) : Charter (asStepWorld W) := by
  have hK := h.supplied_what_gives_nothing_when_doubled_is_nothing
  obtain ⟨⟨n1, u1⟩, ⟨n2, u2⟩, ⟨n3, u3⟩⟩ := h.published_each_record_can_be_undone
  obtain ⟨r1, r2, r3⟩ := h.condition_each_record_only_doubles_at_rest
  obtain ⟨s1, s2, s3⟩ := h.supplied_each_record_splits
  obtain ⟨p1, m1, t1, _, _⟩ :=
    a_record_that_can_be_undone_only_doubles_at_rest_and_splits_is_one_plus_and_minus_the_side_of_a_turn
      hK W.fwd1 W.bck1 n1 u1 r1 s1
  obtain ⟨p2, m2, _, _, _⟩ :=
    a_record_that_can_be_undone_only_doubles_at_rest_and_splits_is_one_plus_and_minus_the_side_of_a_turn
      hK W.fwd2 W.bck2 n2 u2 r2 s2
  obtain ⟨p3, m3, t3, _, _⟩ :=
    a_record_that_can_be_undone_only_doubles_at_rest_and_splits_is_one_plus_and_minus_the_side_of_a_turn
      hK W.fwd3 W.bck3 n3 u3 r3 s3
  have mo := minus_one_among_numbers_with_parts_in_a_ring (K := K)
  refine ⟨hK, ⟨?_, ?_⟩,
    h.ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis, fun a b c => ?_⟩
  · show sideUnit W.fwd1 * sideUnit W.fwd1 = -1
    rw [mo]
    exact t1
  · show sideUnit W.fwd3 * sideUnit W.fwd3 = -1
    rw [mo]
    exact t3
  · show W.step a b c = pmul (halfOf (sideUnit W.fwd3) c)
      (pmul (halfOf (sideUnit W.fwd2) b) (halfOf (sideUnit W.fwd1) a))
    have q1 : pick W.fwd1 W.bck1 a = halfOf (sideUnit W.fwd1) a := by
      cases a
      · exact m1
      · exact p1
    have q2 : pick W.fwd2 W.bck2 b = halfOf (sideUnit W.fwd2) b := by
      cases b
      · exact m2
      · exact p2
    have q3 : pick W.fwd3 W.bck3 c = halfOf (sideUnit W.fwd3) c := by
      cases c
      · exact m3
      · exact p3
    rw [h.supplied_the_step_is_the_three_records_in_a_row, q1, q2, q3]

theorem every_world_that_meets_the_second_cut_of_the_charter_meets_the_published_conditions
    (W : RecordWorld K) (h : CharterSecondCut W) : MeetsThePublishedConditions (asStepWorld W) :=
  every_charter_world_meets_the_published_conditions (asStepWorld W)
    (a_world_that_meets_the_second_cut_of_the_charter_meets_the_first W h)

theorem the_rule_on_file_meets_the_second_cut_of_the_charter
    (hK : ∀ t : K, t + t = 0 → t = 0) : CharterSecondCut (recordWorldOnFile (K := K)) := by
  obtain ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, ⟨a3, b3, c3⟩⟩ :=
    a_record_of_the_rule_on_file_can_be_undone_only_doubles_at_rest_and_splits_along_its_axis
      (K := K)
  have e0 : sideUnit (halfPiece 0 true : PieceK K) = unitK 0 := by
    ext <;> simp only [sideUnit, halfPiece, negK] <;> ring
  have e1 : sideUnit (halfPiece 1 true : PieceK K) = unitK 1 := by
    ext <;> simp only [sideUnit, halfPiece, negK] <;> ring
  have e2 : sideUnit (halfPiece 2 true : PieceK K) = unitK 2 := by
    ext <;> simp only [sideUnit, halfPiece, negK] <;> ring
  obtain ⟨k1, k2⟩ := the_units_with_parts_in_a_ring_meet_the_ruling_on_corners (K := K)
  refine ⟨hK, ⟨⟨4, a1⟩, ⟨4, a2⟩, ⟨4, a3⟩⟩, ⟨b1, b2, b3⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun s1 s2 s3 => ?_⟩
  · exact congrArg PieceK.near c1
  · exact congrArg PieceK.near c2
  · exact congrArg PieceK.near c3
  · show (1 + sideUnit (halfPiece 2 true : PieceK K)) * sideUnit (halfPiece 0 true : PieceK K)
      = sideUnit (halfPiece 1 true : PieceK K) * (1 + sideUnit (halfPiece 2 true : PieceK K))
    rw [e0, e1, e2]
    exact k1
  · show (1 + sideUnit (halfPiece 2 true : PieceK K)) * sideUnit (halfPiece 1 true : PieceK K)
      = -(sideUnit (halfPiece 0 true : PieceK K) * (1 + sideUnit (halfPiece 2 true : PieceK K)))
    rw [e0, e1, e2]
    exact k2
  · cases s1 <;> cases s2 <;> cases s3 <;> rfl

theorem a_rule_that_adds_gives_nothing_for_the_pattern_of_nothing
    (R : (V3 → NumK K) → V3 → NumK K)
    (hadd : ∀ (Q Q' : V3 → NumK K) (x : V3),
      R (fun y => plusK (Q y) (Q' y)) x = plusK (R Q x) (R Q' x))
    (x : V3) : R (fun _ => ⟨0, 0, 0, 0⟩) x = ⟨0, 0, 0, 0⟩ := by
  have e : (fun _ : V3 => plusK (⟨0, 0, 0, 0⟩ : NumK K) ⟨0, 0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ := by
    funext y
    ext <;> simp only [plusK] <;> ring
  have h : R (fun _ : V3 => plusK (⟨0, 0, 0, 0⟩ : NumK K) ⟨0, 0, 0, 0⟩) x
      = plusK (R (fun _ => ⟨0, 0, 0, 0⟩) x) (R (fun _ => ⟨0, 0, 0, 0⟩) x) :=
    hadd (fun _ => ⟨0, 0, 0, 0⟩) (fun _ => ⟨0, 0, 0, 0⟩) x
  have h' : R (fun _ => ⟨0, 0, 0, 0⟩) x
      = plusK (R (fun _ => ⟨0, 0, 0, 0⟩) x) (R (fun _ => ⟨0, 0, 0, 0⟩) x) :=
    (congrArg (fun F => R F x) e).symm.trans h
  have hr := congrArg NumK.r h'
  have hx := congrArg NumK.x h'
  have hy := congrArg NumK.y h'
  have hz := congrArg NumK.z h'
  simp only [plusK] at hr hx hy hz
  refine NumK.ext ?_ ?_ ?_ ?_
  · show (R (fun _ => ⟨0, 0, 0, 0⟩) x).r = 0
    linear_combination -hr
  · show (R (fun _ => ⟨0, 0, 0, 0⟩) x).x = 0
    linear_combination -hx
  · show (R (fun _ => ⟨0, 0, 0, 0⟩) x).y = 0
    linear_combination -hy
  · show (R (fun _ => ⟨0, 0, 0, 0⟩) x).z = 0
    linear_combination -hz

theorem a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis
    (a : ℕ) (R : (V3 → NumK K) → V3 → NumK K)
    (hadd : ∀ (Q Q' : V3 → NumK K) (x : V3),
      R (fun y => plusK (Q y) (Q' y)) x = plusK (R Q x) (R Q' x))
    (hB : ReachesOnlyAlong a R) (n o : V3) (q : NumK K)
    (h1 : ¬((hopBack a o).x = n.x ∧ (hopBack a o).y = n.y ∧ (hopBack a o).z = n.z))
    (h2 : ¬((hopOn a o).x = n.x ∧ (hopOn a o).y = n.y ∧ (hopOn a o).z = n.z)) :
    R (onlyAt n q) o = ⟨0, 0, 0, 0⟩ :=
  (hB (onlyAt n q) (fun _ => ⟨0, 0, 0, 0⟩) o
    ((a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere n (hopBack a o) q).2 h1)
    ((a_pattern_with_a_number_at_one_place_has_it_there_and_nothing_elsewhere n (hopOn a o) q).2 h2)).trans
    (a_rule_that_adds_gives_nothing_for_the_pattern_of_nothing R hadd o)

theorem twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_along_one_axis_is_a_step_of_two_pieces_along_it
    (R : (V3 → NumK K) → V3 → NumK K) (hadd : AddsOnPatterns R) (hA : SameAtEveryPlace R)
    (Q : V3 → NumK K) (x : V3) :
    (ReachesOnlyAlong 0 R → plusK (R Q x) (R Q x)
        = oneAxisStep 0 (piecesOf R 0 true) (piecesOf R 0 false) Q x)
      ∧ (ReachesOnlyAlong 1 R → plusK (R Q x) (R Q x)
        = oneAxisStep 1 (piecesOf R 1 true) (piecesOf R 1 false) Q x)
      ∧ (ReachesOnlyAlong 2 R → plusK (R Q x) (R Q x)
        = oneAxisStep 2 (piecesOf R 2 true) (piecesOf R 2 false) Q x) := by
  have z : ∀ q : NumK K, pact pzero q = ⟨0, 0, 0, 0⟩ := fun q =>
    (what_a_sum_of_pieces_nothing_and_a_plain_number_do_to_a_number pzero pzero 0 q).2.1
  have pz : pieceOf (fun _ : NumK K => (⟨0, 0, 0, 0⟩ : NumK K)) = pzero := by
    ext <;> simp only [pieceOf, pzero, plusK, minusK, negK, qmulK] <;> ring
  refine ⟨fun hB => ?_, fun hB => ?_, fun hB => ?_⟩
  · have hN : ReachesOnlyNeighbours R := fun Q Q' x h => hB Q Q' x (h 0).1 (h 0).2
    have six := twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces R hadd hA hN Q x
    have v1t : piecesOf R 1 true = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopBack 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 0 R hadd.1 hB (hopBack 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v1f : piecesOf R 1 false = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopOn 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 0 R hadd.1 hB (hopOn 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v2t : piecesOf R 2 true = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopBack 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 0 R hadd.1 hB (hopBack 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v2f : piecesOf R 2 false = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopOn 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 0 R hadd.1 hB (hopOn 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    rw [six]
    simp only [sixPieces, oneAxisStep, v1t, v1f, v2t, v2f, z]
    ext <;> simp only [plusK] <;> ring
  · have hN : ReachesOnlyNeighbours R := fun Q Q' x h => hB Q Q' x (h 1).1 (h 1).2
    have six := twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces R hadd hA hN Q x
    have v0t : piecesOf R 0 true = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopBack 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 1 R hadd.1 hB (hopBack 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v0f : piecesOf R 0 false = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopOn 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 1 R hadd.1 hB (hopOn 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v2t : piecesOf R 2 true = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopBack 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 1 R hadd.1 hB (hopBack 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v2f : piecesOf R 2 false = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopOn 2 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 1 R hadd.1 hB (hopOn 2 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) - 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) + 1 = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1)
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    rw [six]
    simp only [sixPieces, oneAxisStep, v0t, v0f, v2t, v2f, z]
    ext <;> simp only [plusK] <;> ring
  · have hN : ReachesOnlyNeighbours R := fun Q Q' x h => hB Q Q' x (h 2).1 (h 2).2
    have six := twice_a_rule_that_adds_is_the_same_at_every_place_and_reaches_only_neighbours_is_a_step_of_six_pieces R hadd hA hN Q x
    have v0t : piecesOf R 0 true = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopBack 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 2 R hadd.1 hB (hopBack 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) - 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) + 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v0f : piecesOf R 0 false = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopOn 0 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 2 R hadd.1 hB (hopOn 0 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) - 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) + 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v1t : piecesOf R 1 true = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopBack 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 2 R hadd.1 hB (hopBack 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) - 1 ∧ (0 : ℤ) + 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    have v1f : piecesOf R 1 false = pzero := by
      have hf : (fun q : NumK K => R (onlyAt (hopOn 1 ⟨0, 0, 0⟩) q) ⟨0, 0, 0⟩) = fun _ => ⟨0, 0, 0, 0⟩ :=
        funext fun q => a_rule_that_reaches_only_along_one_axis_gives_nothing_for_a_number_off_that_axis 2 R hadd.1 hB (hopOn 1 ⟨0, 0, 0⟩) ⟨0, 0, 0⟩ q
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) - 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
        (by
          show ¬((0 : ℤ) = (0 : ℤ) ∧ (0 : ℤ) = (0 : ℤ) + 1 ∧ (0 : ℤ) + 1 = (0 : ℤ))
          intro h
          have h1 := h.1
          have h2 := h.2.1
          have h3 := h.2.2
          omega)
      exact (congrArg pieceOf hf).trans pz
    rw [six]
    simp only [sixPieces, oneAxisStep, v0t, v0f, v1t, v1f, z]
    ext <;> simp only [plusK] <;> ring

end APFPaper6.TurnRuleK
