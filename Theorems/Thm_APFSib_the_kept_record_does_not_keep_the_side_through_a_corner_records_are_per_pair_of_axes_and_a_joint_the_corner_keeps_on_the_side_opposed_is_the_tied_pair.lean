/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_kept_record_does_not_keep_the_side_through_a_corner_records_are_per_pair_of_axes_and_a_joint_the_corner_keeps_on_the_side_opposed_is_the_tied_pair
title: The kept record does not keep the pair's side through a corner: ticks keep the book, records are per pair of
 axes, and three corners return every joint. A joint the common corner keeps, on the side opposed along the reading
 axis, is the tied pair; the corner also keeps a joint on neither side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 12:09: "push", to this seat's next step: test whether the kept-record sentence
 already forces the pair's record of the side opposed to survive a common corner.
status: theorems on supplied definitions: the tie world (APFPaper6.TiedGrid: its book, act, pairRec, contexts as
 pairs of axes), the mark of the pair's sides (TwoWaysGrid.gainPair), the tied pair TwoWays.singlet, jcmul, zeroJ,
 and nextJ (this seat's, unchanged from Closet f8b239d). Research under record 196; no count change.
statement: in words.
 1. A tick of either way keeps the book: a record drawn before a corner stays drawn after it, whatever the field does.
 2. The pair's record is a record of a pair of axes: records at two pairs of axes are two records.
 3. Three common corners return every joint, times 8i. So a record at one pair of axes is never contradicted when the
    world returns to it.
 4. The crossed control is on the side opposed along the reading axis, alike along the next two, and opposed again
    after three corners.
 5. The common corner keeps a joint on neither side, T, by the same factor -2i as the tied pair.
 6. A joint the common corner keeps up to a factor, wholly on the side opposed along the reading axis, is a multiple of
    the tied pair.
 7. The crossed control is kept by the common corner up to no factor.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. That the occupant's joint is kept by the
 common corner is not on file; statement 6 says what it would give.
-/
import Definitions.Def_APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner
import Definitions.Def_APFPaper6_TheTieAsAWord

set_option autoImplicit false

namespace APFSib.TheKeptRecordAndTheCorner

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

/-- 1. A tick of either way keeps the book. -/
theorem a_tick_of_either_way_keeps_the_book (c : APFPaper6.TiedGrid.Ctx) (x : APFPaper6.TiedGrid.St) :
    (APFPaper6.TiedGrid.act (APFPaper6.TiedGrid.Fr.tick1 c) x).1 = x.1 ∧
    (APFPaper6.TiedGrid.act (APFPaper6.TiedGrid.Fr.tick2 c) x).1 = x.1 :=
  ⟨rfl, rfl⟩

/-- 2. The pair's record is a record of a pair of axes. -/
theorem the_pairs_record_is_a_record_of_a_pair_of_axes (c c' : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool)
    (h : APFPaper6.TiedGrid.pairRec c p u = APFPaper6.TiedGrid.pairRec c' p u) : c = c' := by
  have h' := Sum.inr.inj h
  have h1 := congrArg (fun t : V3 × Fin 3 × Fin 3 × Bool => t.2.1) h'
  have h2 := congrArg (fun t : V3 × Fin 3 × Fin 3 × Bool => t.2.2.1) h'
  exact Prod.ext h1 h2

/-- 3. Three common corners return every joint, times 8i. -/
theorem three_common_corners_return_every_joint_times_eight_i (J : Joint2) :
    nextJ (nextJ (nextJ J)) = jcmul 0 8 J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [nextJ, jcmul, cmul, APFPaper6.MarkWorld.relay]
  refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 4. The crossed control along the three axes. -/
theorem the_crossed_control_is_opposed_then_alike_then_alike_then_opposed_again :
    gainPair true ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2) = zeroJ ∧
    gainPair false (nextJ ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2)) = zeroJ ∧
    gainPair false (nextJ (nextJ ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2))) = zeroJ ∧
    gainPair true (nextJ (nextJ (nextJ ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2)))) = zeroJ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gainPair, zeroJ, nextJ, APFPaper6.MarkWorld.relay]

/-- 5. The common corner keeps a joint on neither side, by the tied pair's own factor -2i. -/
theorem the_common_corner_keeps_a_joint_on_neither_side :
    nextJ ((⟨-1, -1, 1, 0⟩, ⟨1, 0, 1, -1⟩) : Joint2) = jcmul 0 (-2) ((⟨-1, -1, 1, 0⟩, ⟨1, 0, 1, -1⟩) : Joint2) ∧
    gainPair true ((⟨-1, -1, 1, 0⟩, ⟨1, 0, 1, -1⟩) : Joint2) ≠ zeroJ ∧
    gainPair false ((⟨-1, -1, 1, 0⟩, ⟨1, 0, 1, -1⟩) : Joint2) ≠ zeroJ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gainPair, zeroJ, nextJ, jcmul, cmul, APFPaper6.MarkWorld.relay]

/-- 6. A joint the common corner keeps up to a factor, wholly on the side opposed along the reading axis, is a
multiple of the tied pair. -/
theorem a_joint_the_common_corner_keeps_on_the_side_opposed_is_the_tied_pair (J : Joint2) (c1 c2 : ℤ)
    (hk : nextJ J = jcmul c1 c2 J) (ho : gainPair true J = zeroJ) :
    ∃ d1 d2 : ℤ, J = jcmul d1 d2 singlet := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp only [gainPair, zeroJ, Prod.mk.injEq, Num4.mk.injEq] at ho
  obtain ⟨⟨rfl, rfl, -, -⟩, ⟨-, -, rfl, rfl⟩⟩ := ho
  have k1 := congrArg (fun J : Joint2 => J.1.r) hk
  have k2 := congrArg (fun J : Joint2 => J.1.x) hk
  simp [nextJ, jcmul, cmul, APFPaper6.MarkWorld.relay] at k1 k2
  refine ⟨c, d, ?_⟩
  simp only [jcmul, singlet, cmul, Prod.mk.injEq, Num4.mk.injEq]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by linarith, by linarith, by ring, by ring⟩⟩

/-- 7. The crossed control is kept by the common corner up to no factor. -/
theorem the_crossed_control_is_kept_by_the_common_corner_up_to_no_factor (c1 c2 : ℤ) :
    nextJ ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2) ≠ jcmul c1 c2 ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2) := by
  intro h
  have h1 := congrArg (fun J : Joint2 => J.1.x) h
  simp [nextJ, jcmul, cmul, APFPaper6.MarkWorld.relay] at h1

end APFSib.TheKeptRecordAndTheCorner
