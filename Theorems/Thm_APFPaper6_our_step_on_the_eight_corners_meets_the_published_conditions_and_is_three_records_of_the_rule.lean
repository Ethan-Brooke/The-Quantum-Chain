/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_our_step_on_the_eight_corners_meets_the_published_conditions_and_is_three_records_of_the_rule
title: Our step, written as eight pieces on the eight corners, can be undone in the published sense, its pieces add to one, the half turns keep it, and it is three records of the rule; and a way's number is a pseudoreal two-part carrier
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:25 HST: "yes - lets get after this with full focus and intent" and "would be
 awesome if it connected to other parts of APF also". Def_APFPaper6_APieceAndAStepOnTheEightCorners (this
 pass); Def_APFPaper6_AWaysNumberWithPartsInAnyRing and the theorem file of pass 159. The codebank's
 `apf/gauge.py`, as quoted in this seat's note of pass 122: its line 1236 asks for "A faithful pseudoreal
 2-dimensional carrier (chiral carrier)."
consumes_inputs: none.
standing: PROVED, for the numbers, pieces and conditions of this seat's definition files, with parts in any
 commutative ring. Nothing here is derived from the declared inputs. The conditions are this seat's
 writing of the published ones.
statement:
 (one_piece_after_another_acts_as_their_product) pmul is what doing one piece and then another does.
 (a_piece_acts_on_a_sum_part_by_part; a_record_is_two_pieces) a record is the piece of a hop forward on
 the number one hop back, plus the piece of a hop back on the number one hop on.
 (the_eight_pieces_of_our_step) the eight pieces written out: every part is one or minus one.
 (our_step_overlaps_itself_with_weight_sixty_four; our_step_does_not_overlap_a_shifted_copy_of_itself)
 the two halves of the next.
 (our_step_can_be_undone) CanBeUndone for our step with 64 for one: each record doubles, so the eight
 pieces are eight times the true ones.
 (the_pieces_of_our_step_add_to_eight) AddsTo with 8 for one.
 (the_half_turns_keep_our_step) KeptByHalfTurns, the relabelling being the unit of the axis on the near
 side.
 (three_records_of_the_rule_are_our_step) the records x, y, z of the rule with parts in a ring, at a
 place, are the eight pieces of our step on the numbers at the eight corners.
 (a_ways_number_is_a_pseudoreal_two_part_carrier) j on the far side, taken twice, is the reverse; it goes
 past every number on the near side; and it does not go past i on the far side but reverses it.
reading: by hand, this seat's. The last theorem is the shape the codebank's gauge chain asks of its chiral
 carrier: two parts over i on the far side, a second map that squares to minus one and reverses i, and
 the near side acting through both. That the grid world's number IS that carrier is not claimed.
not_claimed: that any step meeting the conditions is ours (the published theorem; not typed); that the
 conditions as written are the published ones (by reading); equal strengths; rank one; anything about
 the gauge chain beyond the shape named.
-/
import Definitions.Def_APFPaper6_APieceAndAStepOnTheEightCorners
import Theorems.Thm_APFPaper6_with_parts_in_any_ring_the_ruling_forces_square_sides_and_three_records_on_any_wave_have_the_published_coefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem one_piece_after_another_acts_as_their_product (P P' : PieceK K) (Q : NumK K) :
    pact (pmul P P') Q = pact P (pact P' Q) := by
  ext <;> simp only [pact, pmul, plusK, minusK, qmulK] <;> ring

theorem a_piece_acts_on_a_sum_part_by_part (P : PieceK K) (A B : NumK K) :
    pact P (plusK A B) = plusK (pact P A) (pact P B) := by
  ext <;> simp only [pact, plusK, qmulK] <;> ring

theorem a_record_is_two_pieces (a : ℕ) (Q : V3 → NumK K) (x : V3) :
    recordK a Q x = plusK (pact (halfPiece a true) (Q (hopBack a x)))
      (pact (halfPiece a false) (Q (hopOn a x))) := by
  ext <;> simp only [recordK, sideK, pact, halfPiece, negK, plusK, minusK, qmulK] <;> ring

theorem the_eight_pieces_of_our_step :
    (ourPiece true true true : PieceK K) = ⟨⟨1, 1, -1, 1⟩, ⟨1, -1, -1, -1⟩⟩
      ∧ (ourPiece false true true : PieceK K) = ⟨⟨1, 1, 1, -1⟩, ⟨-1, 1, -1, -1⟩⟩
      ∧ (ourPiece true false true : PieceK K) = ⟨⟨1, -1, -1, -1⟩, ⟨-1, -1, 1, -1⟩⟩
      ∧ (ourPiece false false true : PieceK K) = ⟨⟨1, -1, 1, 1⟩, ⟨1, 1, 1, -1⟩⟩
      ∧ (ourPiece true true false : PieceK K) = ⟨⟨1, -1, 1, 1⟩, ⟨-1, -1, -1, 1⟩⟩
      ∧ (ourPiece false true false : PieceK K) = ⟨⟨1, -1, -1, -1⟩, ⟨1, 1, -1, 1⟩⟩
      ∧ (ourPiece true false false : PieceK K) = ⟨⟨1, 1, 1, -1⟩, ⟨1, -1, 1, 1⟩⟩
      ∧ (ourPiece false false false : PieceK K) = ⟨⟨1, 1, -1, 1⟩, ⟨-1, 1, 1, 1⟩⟩ := by
  obtain ⟨u0, u1, u2⟩ := the_three_units (K := K)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp only [ourPiece, halfPiece, pmul, negK, plusK, minusK, qmulK, u0, u1, u2] <;> ring

theorem the_pieces_of_our_step_add_to_eight : AddsTo (ourPiece (K := K)) 8 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := the_eight_pieces_of_our_step (K := K)
  unfold AddsTo
  simp only [sumOver, List.foldr, p1, p2, p3, p4, p5, p6, p7, p8]
  ext <;> simp only [padd, pzero, pscal, plusK] <;> ring

theorem our_step_overlaps_itself_with_weight_sixty_four :
    overlapOne (ourPiece (K := K)) Gap.same Gap.same Gap.same = pscal 64
      ∧ overlapOther (ourPiece (K := K)) Gap.same Gap.same Gap.same = pscal 64 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := the_eight_pieces_of_our_step (K := K)
  constructor <;>
    (simp only [overlapOne, overlapOther, sumOver, gapPairs, List.foldr, p1, p2, p3, p4, p5, p6, p7, p8]
     ext <;> simp only [pmul, padj, padd, pzero, pscal, conjK, negK, plusK, minusK, qmulK] <;> ring)

theorem our_step_does_not_overlap_a_shifted_copy_of_itself (g1 g2 g3 : Gap)
    (h : ¬(g1 = Gap.same ∧ g2 = Gap.same ∧ g3 = Gap.same)) :
    overlapOne (ourPiece (K := K)) g1 g2 g3 = pzero
      ∧ overlapOther (ourPiece (K := K)) g1 g2 g3 = pzero := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := the_eight_pieces_of_our_step (K := K)
  cases g1 <;> cases g2 <;> cases g3 <;>
    first
      | exact absurd ⟨rfl, rfl, rfl⟩ h
      | (constructor <;>
          (simp only [overlapOne, overlapOther, sumOver, gapPairs, List.foldr, p1, p2, p3, p4, p5, p6, p7, p8]
           ext <;> simp only [pmul, padj, padd, pzero, conjK, negK, plusK, minusK, qmulK] <;> ring))

theorem our_step_can_be_undone : CanBeUndone (ourPiece (K := K)) 64 :=
  ⟨our_step_overlaps_itself_with_weight_sixty_four.1,
    our_step_overlaps_itself_with_weight_sixty_four.2,
    our_step_does_not_overlap_a_shifted_copy_of_itself⟩

theorem the_half_turns_keep_our_step : KeptByHalfTurns (ourPiece (K := K)) := by
  obtain ⟨u0, u1, u2⟩ := the_three_units (K := K)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := the_eight_pieces_of_our_step (K := K)
  refine ⟨⟨unitK 0, ⟨0, 0, 0, 0⟩⟩, ⟨negK (unitK 0), ⟨0, 0, 0, 0⟩⟩,
    ⟨unitK 1, ⟨0, 0, 0, 0⟩⟩, ⟨negK (unitK 1), ⟨0, 0, 0, 0⟩⟩,
    ⟨unitK 2, ⟨0, 0, 0, 0⟩⟩, ⟨negK (unitK 2), ⟨0, 0, 0, 0⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp only [pmul, pscal, negK, plusK, minusK, qmulK, u0] <;> ring
  · ext <;> simp only [pmul, pscal, negK, plusK, minusK, qmulK, u1] <;> ring
  · ext <;> simp only [pmul, pscal, negK, plusK, minusK, qmulK, u2] <;> ring
  · intro s1 s2 s3
    cases s1 <;> cases s2 <;> cases s3 <;>
      (simp only [Bool.not_true, Bool.not_false, p1, p2, p3, p4, p5, p6, p7, p8, u0]
       ext <;> simp only [pmul, plusK, minusK, qmulK] <;> ring)
  · intro s1 s2 s3
    cases s1 <;> cases s2 <;> cases s3 <;>
      (simp only [Bool.not_true, Bool.not_false, p1, p2, p3, p4, p5, p6, p7, p8, u1]
       ext <;> simp only [pmul, plusK, minusK, qmulK] <;> ring)
  · intro s1 s2 s3
    cases s1 <;> cases s2 <;> cases s3 <;>
      (simp only [Bool.not_true, Bool.not_false, p1, p2, p3, p4, p5, p6, p7, p8, u2]
       ext <;> simp only [pmul, plusK, minusK, qmulK] <;> ring)

theorem three_records_of_the_rule_are_our_step (Q : V3 → NumK K) (x : V3) :
    runK [0, 1, 2] Q x
      = plusK
          (plusK
            (plusK (pact (ourPiece true true true) (Q (hopBack 0 (hopBack 1 (hopBack 2 x)))))
              (pact (ourPiece false true true) (Q (hopOn 0 (hopBack 1 (hopBack 2 x))))))
            (plusK (pact (ourPiece true false true) (Q (hopBack 0 (hopOn 1 (hopBack 2 x)))))
              (pact (ourPiece false false true) (Q (hopOn 0 (hopOn 1 (hopBack 2 x)))))))
          (plusK
            (plusK (pact (ourPiece true true false) (Q (hopBack 0 (hopBack 1 (hopOn 2 x)))))
              (pact (ourPiece false true false) (Q (hopOn 0 (hopBack 1 (hopOn 2 x))))))
            (plusK (pact (ourPiece true false false) (Q (hopBack 0 (hopOn 1 (hopOn 2 x)))))
              (pact (ourPiece false false false) (Q (hopOn 0 (hopOn 1 (hopOn 2 x))))))) := by
  show recordK 2 (recordK 1 (recordK 0 Q)) x = _
  simp only [a_record_is_two_pieces, a_piece_acts_on_a_sum_part_by_part,
    ← one_piece_after_another_acts_as_their_product, ourPiece]

theorem a_ways_number_is_a_pseudoreal_two_part_carrier (a Q : NumK K) :
    qmulK (qmulK Q ⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩ = negK Q
      ∧ qmulK (qmulK a Q) ⟨0, 0, 1, 0⟩ = qmulK a (qmulK Q ⟨0, 0, 1, 0⟩)
      ∧ qmulK (qmulK Q ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩
          = negK (qmulK (qmulK Q ⟨0, 0, 1, 0⟩) ⟨0, 1, 0, 0⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp only [qmulK, negK] <;> ring

end APFPaper6.TurnRuleK
