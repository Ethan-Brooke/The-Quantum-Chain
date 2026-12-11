/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_a_charter_world_has_square_sides_the_world_on_file_meets_the_charter_and_the_published_conditions
title: In any world that meets the charter the three sides are square and the third is the product of the first two; the world on file meets the charter and the published conditions; and in any step that can be undone a piece times the reverse of the opposite piece is nothing
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:43 HST: "yes". Def_APFPaper6_TheCharterOfTheStep (this pass); the theorem
 files of passes 159 and 161. For the last theorem: G. M. D'Ariano and P. Perinotti, arXiv 1306.1934v2,
 Appendix A, the condition for a displacement of twice a step, read on the page (note of pass 154).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED. Nothing here is derived from the declared inputs.
statement:
 (in_a_charter_world_the_sides_are_square_and_the_third_is_the_product) from three lines of the charter:
 halving, the units are turns, and the ruling of 2026-11-21 08:14 HST. The line on three records is not
 used.
 (the_step_on_file_is_three_records_with_the_units_on_file).
 (the_world_on_file_meets_the_charter) given halving in the ring of parts.
 (the_world_on_file_meets_the_published_conditions).
 (in_a_step_that_can_be_undone_a_piece_times_the_reverse_of_the_opposite_piece_is_nothing) for ANY step on
 the eight corners that can be undone, with any number for one: the piece that goes forward along all
 three axes, times the reverse of the piece that goes back along all three, is nothing; and the other
 way about. The first step of the published first lemma.
reading: by hand, this seat's. That every world meeting the charter meets the published conditions is NOT
 typed: it is typed for the world on file only.
not_claimed: that the charter is complete; that its names settle any standing; rank one for a piece; the
 published theorem.
-/
import Definitions.Def_APFPaper6_TheCharterOfTheStep
import Theorems.Thm_APFPaper6_our_step_on_the_eight_corners_meets_the_published_conditions_and_is_three_records_of_the_rule
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

theorem in_a_charter_world_the_sides_are_square_and_the_third_is_the_product
    (W : StepWorld K) (h : Charter W) :
    W.third * W.first = -(W.first * W.third) ∧ W.second = W.third * W.first
      ∧ W.third = W.first * W.second ∧ W.first * W.second = -(W.second * W.first)
      ∧ W.second * W.third = -(W.third * W.second) :=
  under_the_ruling_on_corners_the_units_of_a_number_with_parts_in_a_ring_are_square
    h.supplied_what_gives_nothing_when_doubled_is_nothing W.first W.second W.third
    h.supplied_the_units_are_turns.1 h.supplied_the_units_are_turns.2
    h.ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis.1
    h.ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis.2

theorem the_step_on_file_is_three_records_with_the_units_on_file (s1 s2 s3 : Bool) :
    (ourPiece s1 s2 s3 : PieceK K)
      = pmul (halfOf (unitK 2) s3) (pmul (halfOf (unitK 1) s2) (halfOf (unitK 0) s1)) := by
  cases s1 <;> cases s2 <;> cases s3 <;> rfl

theorem the_world_on_file_meets_the_charter (hK : ∀ t : K, t + t = 0 → t = 0) :
    Charter (worldOnFile (K := K)) where
  supplied_what_gives_nothing_when_doubled_is_nothing := hK
  supplied_the_units_are_turns := by
    obtain ⟨u0, _, u2⟩ := the_three_units (K := K)
    constructor <;> ext <;>
      simp only [worldOnFile, the_ring_product_is_qmulK, the_one_of_the_ring_with_parts,
        the_ring_reverse_is, qmulK, u0, u2] <;> ring
  ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis :=
    the_units_with_parts_in_a_ring_meet_the_ruling_on_corners
  supplied_the_step_is_three_records_one_along_each_axis :=
    the_step_on_file_is_three_records_with_the_units_on_file

theorem the_world_on_file_meets_the_published_conditions :
    MeetsThePublishedConditions (worldOnFile (K := K)) :=
  ⟨our_step_can_be_undone, the_pieces_of_our_step_add_to_eight, the_half_turns_keep_our_step⟩

theorem in_a_step_that_can_be_undone_a_piece_times_the_reverse_of_the_opposite_piece_is_nothing
    (A : Bool → Bool → Bool → PieceK K) (n : K) (h : CanBeUndone A n) :
    pmul (A true true true) (padj (A false false false)) = pzero
      ∧ pmul (A false false false) (padj (A true true true)) = pzero := by
  have e : ∀ X : PieceK K, padd (padd (padd X pzero) pzero) pzero = X := by
    intro X
    ext <;> simp only [padd, pzero, plusK] <;> ring
  have hup := (h.2.2 Gap.up Gap.up Gap.up (fun hh => Gap.noConfusion hh.1)).1
  have hdown := (h.2.2 Gap.down Gap.down Gap.down (fun hh => Gap.noConfusion hh.1)).1
  simp only [overlapOne, sumOver, gapPairs, List.foldr, e] at hup hdown
  exact ⟨hup, hdown⟩

end APFPaper6.TurnRuleK
