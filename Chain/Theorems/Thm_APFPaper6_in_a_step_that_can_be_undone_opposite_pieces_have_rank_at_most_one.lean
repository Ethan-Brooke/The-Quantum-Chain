/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_in_a_step_that_can_be_undone_opposite_pieces_have_rank_at_most_one
title: A piece whose product with a piece that is not nothing is nothing has rank at most one; so in any step that can be undone, of two opposite pieces neither of which is nothing, each has rank at most one; and each piece of our step has
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:55 HST: "do both in the order you thinnk best".
 Def_APFPaper6_TheRankOfAPiece (this pass); the theorem files of passes 161 and 162. The published first
 lemma: G. M. D'Ariano and P. Perinotti, arXiv 1306.1934v2, Appendix A, eqs. A1 to A3, read on the page
 (notes of passes 154 and 155).
consumes_inputs: none.
standing: PROVED ON THE HYPOTHESES NAMED. Nothing here is derived from the declared inputs. The parts lie
 in a commutative ring with two hypotheses: a product is nothing only if a factor is (no zero divisors),
 and a sum of two squares is nothing only if both are (`hsq`). The real numbers meet both.
statement:
 (the_reverse_of_the_reverse_of_a_piece_is_the_piece; the_reverse_of_nothing_is_nothing;
 a_piece_whose_reverse_is_nothing_is_nothing).
 (a_piece_that_kills_a_piece_that_is_not_nothing_has_rank_at_most_one) if P after R is nothing and R is
 not nothing, P has rank at most one.
 (in_a_step_that_can_be_undone_opposite_pieces_have_rank_at_most_one) for ANY step on the eight corners
 that can be undone, with any number for one: if neither the piece that goes forward along all three
 axes nor the piece that goes back along all three is nothing, each has rank at most one.
 (each_piece_of_our_step_has_rank_at_most_one).
reading: by hand, this seat's. This is the published first lemma for one pair of opposite corners; the
 other three pairs go the same way and are not typed. The published form also has the two pieces'
 ranges square to each other; not typed.
not_claimed: rank exactly one as a notion beyond "at most one and not nothing"; the other pairs of
 corners; equal strengths; the published theorem.
-/
import Definitions.Def_APFPaper6_TheRankOfAPiece
import Theorems.Thm_APFPaper6_a_charter_world_has_square_sides_the_world_on_file_meets_the_charter_and_the_published_conditions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

theorem the_reverse_of_the_reverse_of_a_piece_is_the_piece (Q : PieceK K) : padj (padj Q) = Q := by
  ext <;> simp only [padj, conjK, negK] <;> ring

theorem the_reverse_of_nothing_is_nothing : padj (pzero : PieceK K) = pzero := by
  ext <;> simp only [padj, pzero, conjK, negK] <;> ring

theorem a_piece_whose_reverse_is_nothing_is_nothing (Q : PieceK K) (h : padj Q = pzero) :
    Q = pzero := by
  rw [← the_reverse_of_the_reverse_of_a_piece_is_the_piece Q, h, the_reverse_of_nothing_is_nothing]

theorem a_piece_that_kills_a_piece_that_is_not_nothing_has_rank_at_most_one [NoZeroDivisors K]
    (hsq : ∀ α β : K, α * α + β * β = 0 → α = 0 ∧ β = 0)
    (P R : PieceK K) (h : pmul P R = pzero) (hR : R ≠ pzero) : RankAtMostOne P := by
  have k1 : minusK (qmulK (conjK P.near) (pmul P R).near) (qmulK (conjK P.far) (pmul P R).far)
      = minusK (scaleK (normK P.near - normK P.far) R.near)
          (scaleK (2 * dotK P.near P.far) R.far) := by
    ext <;> simp only [pmul, conjK, minusK, plusK, qmulK, scaleK, normK, dotK] <;> ring
  have k2 : plusK (qmulK (conjK P.near) (pmul P R).far) (qmulK (conjK P.far) (pmul P R).near)
      = plusK (scaleK (normK P.near - normK P.far) R.far)
          (scaleK (2 * dotK P.near P.far) R.near) := by
    ext <;> simp only [pmul, conjK, minusK, plusK, qmulK, scaleK, normK, dotK] <;> ring
  have z1 : ∀ a b : NumK K, minusK (qmulK a ⟨0, 0, 0, 0⟩) (qmulK b ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩ := by
    intro a b
    ext <;> simp only [minusK, qmulK] <;> ring
  have z2 : ∀ a b : NumK K, plusK (qmulK a ⟨0, 0, 0, 0⟩) (qmulK b ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩ := by
    intro a b
    ext <;> simp only [plusK, qmulK] <;> ring
  rw [h] at k1 k2
  simp only [pzero] at k1 k2
  rw [z1] at k1
  rw [z2] at k2
  unfold RankAtMostOne
  generalize normK P.near - normK P.far = N at k1 k2 ⊢
  generalize 2 * dotK P.near P.far = D at k1 k2 ⊢
  have ar := congrArg NumK.r k1
  have ax := congrArg NumK.x k1
  have ay := congrArg NumK.y k1
  have az := congrArg NumK.z k1
  have br := congrArg NumK.r k2
  have bx := congrArg NumK.x k2
  have bY := congrArg NumK.y k2
  have bz := congrArg NumK.z k2
  simp only [minusK, plusK, scaleK] at ar ax ay az br bx bY bz
  by_contra hne
  have hs : N * N + D * D ≠ 0 := fun hz => hne (hsq N D hz)
  have key : ∀ x y : K, 0 = N * x - D * y → 0 = N * y + D * x → x = 0 ∧ y = 0 := by
    intro x y a b
    have hx : (N * N + D * D) * x = 0 := by linear_combination (-N) * a + (-D) * b
    have hy : (N * N + D * D) * y = 0 := by linear_combination (-N) * b + D * a
    exact ⟨(mul_eq_zero.mp hx).resolve_left hs, (mul_eq_zero.mp hy).resolve_left hs⟩
  obtain ⟨nr, fr⟩ := key _ _ ar br
  obtain ⟨nx, fx⟩ := key _ _ ax bx
  obtain ⟨ny, fy⟩ := key _ _ ay bY
  obtain ⟨nz, fz⟩ := key _ _ az bz
  apply hR
  ext
  · exact nr
  · exact nx
  · exact ny
  · exact nz
  · exact fr
  · exact fx
  · exact fy
  · exact fz

theorem in_a_step_that_can_be_undone_opposite_pieces_have_rank_at_most_one [NoZeroDivisors K]
    (hsq : ∀ α β : K, α * α + β * β = 0 → α = 0 ∧ β = 0)
    (A : Bool → Bool → Bool → PieceK K) (n : K) (h : CanBeUndone A n)
    (hf : A true true true ≠ pzero) (hb : A false false false ≠ pzero) :
    RankAtMostOne (A true true true) ∧ RankAtMostOne (A false false false) := by
  obtain ⟨h1, h2⟩ :=
    in_a_step_that_can_be_undone_a_piece_times_the_reverse_of_the_opposite_piece_is_nothing A n h
  exact ⟨a_piece_that_kills_a_piece_that_is_not_nothing_has_rank_at_most_one hsq _ _ h1
      (fun e => hb (a_piece_whose_reverse_is_nothing_is_nothing _ e)),
    a_piece_that_kills_a_piece_that_is_not_nothing_has_rank_at_most_one hsq _ _ h2
      (fun e => hf (a_piece_whose_reverse_is_nothing_is_nothing _ e))⟩

theorem each_piece_of_our_step_has_rank_at_most_one (s1 s2 s3 : Bool) :
    RankAtMostOne (ourPiece s1 s2 s3 : PieceK K) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := the_eight_pieces_of_our_step (K := K)
  cases s1 <;> cases s2 <;> cases s3 <;>
    (simp only [RankAtMostOne, p1, p2, p3, p4, p5, p6, p7, p8, normK, dotK]
     constructor <;> ring)

end APFPaper6.TurnRuleK
