/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_a_full_turn_of_a_way_is_minus_one_a_joint_the_exchange_of_the_two_ways_negates_is_the_tied_pair_so_exchange_as_a_full_turn_gives_the_tie
title: A full turn of a way is minus one. A joint the exchange of the two ways negates is the tied pair. So exchange
 acting as a full turn of one way gives the tie
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 03:45: "You take exclusion". Auditor 213: on the opposed domain, nought at
 the both-advance corner is equivalent to exchange taking the joint to its negative; pairing two identical inputs
 gives positive exchange symmetry. The exchange of the two ways is the master's swapJ.
status: theorems on supplied definitions: swapJ, gainPair, zeroJ, jcmul, singlet (APFPaper6), Sib's bothAdvance and
 crossedControl (Closet f365280, copied byte for byte with nextJ), and this packet's headTurn, turnFirst and negJ.
 Research under record 196; no count change.
statement: in words.
 1. The heading turn taken twice is minus one, on a way's number.
 2. The heading turn of the first way of a joint, taken twice, negates the joint.
 3. The exchange of the two ways keeps the two entries on one heading and exchanges the two opposed entries.
 4. A joint the exchange negates is a multiple of the tied pair; the tied pair is negated by the exchange.
 5. Such a joint has nothing on one heading (wholly opposed along the reading axis), and its both-advance entry is
    nought.
 6. (The spin-statistics sentence, as a hypothesis.) If exchanging the two ways acts on a joint as the full turn of
    its first way, the joint is a multiple of the tied pair, wholly opposed, with both-advance entry nought.
 7. The crossed control is kept by the exchange (the other sign), and its both-advance entry is 2i.
note: What it shows. Exclusion and the tie are one statement about the sign of the exchange. With exchange sign -1
 the joint is the tied pair, and both ways on one heading has amplitude nought (5); with +1 the crossed control is
 allowed and both may advance together (7). The sign a full turn of a way gives is on file as algebra: -1 (1, 2).
 What is not on file is the sentence linking the two signs (6): exchanging two copies of the occupant at one place
 acts as a full turn of one of them. That sentence presupposes the two are copies of one kind (Auditor 213: record
 155 separates a composite of two occupants from a family of one). No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfAWayItsFullTurnOnTheFirstWayOfAJointAndTheJointNegated

set_option autoImplicit false

namespace APFSib.Exclusion

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheBothAdvanceEntry
  APFSib.TheTieAlongTheAxes

/-- 1. A full turn of a way is minus one. -/
theorem a_full_turn_of_a_way_is_minus_one (q : Num4) :
    headTurn (headTurn q) = ⟨-q.r, -q.x, -q.y, -q.z⟩ := by
  simp [headTurn]

/-- 2. A full turn of the first way of a joint negates the joint. -/
theorem a_full_turn_of_the_first_way_negates_the_joint (J : Joint2) : turnFirst (turnFirst J) = negJ J := by
  simp [turnFirst, negJ]

/-- 3. The exchange keeps the entries on one heading and exchanges the two opposed entries. -/
theorem the_exchange_keeps_one_heading_and_exchanges_the_opposed_entries (J : Joint2) :
    ((swapJ J).1.r, (swapJ J).1.x, (swapJ J).2.y, (swapJ J).2.z) = (J.1.r, J.1.x, J.2.y, J.2.z) ∧
      ((swapJ J).1.y, (swapJ J).1.z) = (J.2.r, J.2.x) ∧ ((swapJ J).2.r, (swapJ J).2.x) = (J.1.y, J.1.z) := by
  simp [swapJ]

/-- 4. A joint the exchange negates is a multiple of the tied pair; the tied pair is negated. -/
theorem a_joint_the_exchange_negates_is_a_multiple_of_the_tied_pair (J : Joint2) :
    (swapJ J = negJ J → ∃ c1 c2 : ℤ, J = jcmul c1 c2 singlet) ∧ swapJ singlet = negJ singlet := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, k⟩⟩ := J
    simp [swapJ, negJ] at h
    refine ⟨c, d, ?_⟩
    simp [jcmul, cmul, singlet]
    omega
  · simp [swapJ, negJ, singlet]

/-- 5. Such a joint is wholly opposed, and its both-advance entry is nought. -/
theorem so_it_has_nothing_on_one_heading_and_its_both_advance_entry_is_nought (J : Joint2)
    (h : swapJ J = negJ J) : gainPair true J = zeroJ ∧ bothAdvance J = (0, 0) := by
  obtain ⟨c1, c2, rfl⟩ := (a_joint_the_exchange_negates_is_a_multiple_of_the_tied_pair J).1 h
  refine ⟨?_, ?_⟩
  · simp [gainPair, zeroJ, jcmul, cmul, singlet]
  · simp [bothAdvance, nextJ, jcmul, cmul, singlet, APFPaper6.MarkWorld.relay]

/-- 6. If exchanging the two ways acts as the full turn of the first way, the joint is the tied pair. -/
theorem exchange_acting_as_a_full_turn_of_one_way_gives_the_tie (J : Joint2)
    (hss : swapJ J = turnFirst (turnFirst J)) :
    (∃ c1 c2 : ℤ, J = jcmul c1 c2 singlet) ∧ gainPair true J = zeroJ ∧ bothAdvance J = (0, 0) := by
  rw [a_full_turn_of_the_first_way_negates_the_joint] at hss
  exact ⟨(a_joint_the_exchange_negates_is_a_multiple_of_the_tied_pair J).1 hss,
    so_it_has_nothing_on_one_heading_and_its_both_advance_entry_is_nought J hss⟩

/-- 7. The crossed control is kept by the exchange, and its both-advance entry is 2i. -/
theorem the_crossed_control_is_kept_by_the_exchange :
    swapJ crossedControl = crossedControl ∧ bothAdvance crossedControl = (0, 2) := by
  refine ⟨?_, ?_⟩
  · simp [swapJ, crossedControl]
  · simp [bothAdvance, nextJ, crossedControl, APFPaper6.MarkWorld.relay]

end APFSib.Exclusion
