/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_the_exchange_carries_a_move_of_one_way_to_the_other_moves_made_alike_keep_each_exchange_sign_so_no_word_of_them_selects_the_sign
title: The exchange carries a move of one way to the same move of the other. Moves made alike on both ways keep each
 exchange sign, so no word of them selects the sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 03:57: "Keep pushing", on the exclusion route. Closet b45caa3: exclusion and
 the tie are one statement, that the exchange of the two ways negates the joint; the sentence linking that sign to
 a full turn is not on file.
status: theorems on supplied definitions: opOn, actFirst, actSecond, turnBoth, singlet, gainPair, zeroJ, swapJ
 (APFPaper6), Sib's nextJ (f8b239d), crossedControl (f365280) and negJ (b45caa3), copied byte for byte, and this
 packet's bothAlike and runBoth. Research under record 196; no count change.
statement: in words.
 1. The exchange carries a move of the first way to the same move of the second way, and the reverse.
 2. A move made alike on both ways commutes with the exchange, and with negation.
 3. So a joint the exchange keeps is kept by it after such a move, and a joint the exchange negates is still
    negated.
 4. The same holds for any word of moves made alike on both ways.
 5. The common corner is such a move: nextJ is turnBoth, the relay made alike on both ways.
 6. Both signs hold opposed joints: the tied pair is negated by the exchange, the crossed control kept.
 7. A move of one way alone mixes the signs: the heading turn of the first way alone carries the tied pair to a
    joint the exchange keeps.
note: What it shows. For two copies of one kind, a move that treats them alike is a move made alike on both ways.
 Every such word keeps the exchange sign (4), the common corner among them (5), and both signs are inhabited on the
 opposed domain (6). A move of one way alone mixes them (7); so where the chain moves one way alone, the two ways
 are not being treated as copies of one kind, and the exchange sign is no symmetry there at all. So no word of the chain made alike on both ways selects the sign: it is a choice of sector,
 as P10's is (Sib 583 to 585). In physics this is the symmetrization postulate's superselection; in quantum
 mechanics without relativity the spin-statistics connection is not a theorem, and the known proofs add Lorentz
 covariance with positive energy, or a topological premise on framed copies. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_AMoveMadeAlikeOnBothWaysAndAWordOfSuchMoves

set_option autoImplicit false

namespace APFSib.ExchangeSector

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheBothAdvanceEntry
  APFSib.TheTieAlongTheAxes APFSib.Exclusion

/-- 1. The exchange carries a move of the first way to the same move of the second, and the reverse. -/
theorem the_exchange_carries_a_move_of_one_way_to_the_same_move_of_the_other (A B : Num4) (J : Joint2) :
    swapJ (actFirst A B J) = actSecond A B (swapJ J) ∧ swapJ (actSecond A B J) = actFirst A B (swapJ J) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  obtain ⟨p, q, r, s⟩ := A
  obtain ⟨t, u, v, w⟩ := B
  refine ⟨?_, ?_⟩ <;>
  · simp only [swapJ, actFirst, actSecond, opOn, nadd, cmul]
    refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 2. A move made alike on both ways commutes with the exchange and with negation. -/
theorem a_move_made_alike_commutes_with_the_exchange_and_with_negation (A B : Num4) (J : Joint2) :
    swapJ (bothAlike A B J) = bothAlike A B (swapJ J) ∧ negJ (bothAlike A B J) = bothAlike A B (negJ J) := by
  refine ⟨?_, ?_⟩
  · have h1 := the_exchange_carries_a_move_of_one_way_to_the_same_move_of_the_other A B
    simp only [bothAlike]
    rw [(h1 _).1, (h1 _).2]
    obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
    obtain ⟨p, q, r, s⟩ := A
    obtain ⟨t, u, v, w⟩ := B
    simp only [swapJ, actFirst, actSecond, opOn, nadd, cmul]
    refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring
  · obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
    obtain ⟨p, q, r, s⟩ := A
    obtain ⟨t, u, v, w⟩ := B
    simp only [negJ, bothAlike, actFirst, actSecond, opOn, nadd, cmul]
    refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 3. A move made alike keeps each exchange sign. -/
theorem a_move_made_alike_keeps_each_exchange_sign (A B : Num4) (J : Joint2) :
    (swapJ J = J → swapJ (bothAlike A B J) = bothAlike A B J) ∧
      (swapJ J = negJ J → swapJ (bothAlike A B J) = negJ (bothAlike A B J)) := by
  obtain ⟨hs, hn⟩ := a_move_made_alike_commutes_with_the_exchange_and_with_negation A B J
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hs, h]
  · rw [hs, h, hn]

/-- 4. Any word of moves made alike on both ways keeps each exchange sign. -/
theorem a_word_of_moves_made_alike_keeps_each_exchange_sign (ms : List (Num4 × Num4)) (J : Joint2) :
    (swapJ J = J → swapJ (runBoth ms J) = runBoth ms J) ∧
      (swapJ J = negJ J → swapJ (runBoth ms J) = negJ (runBoth ms J)) := by
  induction ms with
  | nil => exact ⟨id, id⟩
  | cons m ms ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (a_move_made_alike_keeps_each_exchange_sign m.1 m.2 _).1 (ih.1 h)
    · exact (a_move_made_alike_keeps_each_exchange_sign m.1 m.2 _).2 (ih.2 h)

/-- 5. The common corner is the relay made alike on both ways. -/
theorem the_common_corner_is_the_relay_made_alike_on_both_ways (J : Joint2) :
    nextJ J = bothAlike ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J ∧ turnBoth J = bothAlike ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  refine ⟨?_, rfl⟩
  simp only [nextJ, bothAlike, actFirst, actSecond, opOn, nadd, cmul, APFPaper6.MarkWorld.relay]
  refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 6. Both signs hold opposed joints: the tied pair is negated by the exchange, the crossed control kept. -/
theorem both_exchange_signs_hold_opposed_joints :
    (gainPair true singlet = zeroJ ∧ swapJ singlet = negJ singlet) ∧
      (gainPair true crossedControl = zeroJ ∧ swapJ crossedControl = crossedControl) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [gainPair, zeroJ, singlet]
  · simp [swapJ, negJ, singlet]
  · simp [gainPair, zeroJ, crossedControl]
  · simp [swapJ, crossedControl]

/-- 7. The heading turn of the first way alone carries the tied pair to a joint the exchange keeps. -/
theorem a_turn_of_one_way_alone_carries_the_tied_pair_to_the_kept_sign :
    Exclusion.turnFirst singlet = ((⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩) : Joint2) ∧
      swapJ (Exclusion.turnFirst singlet) = Exclusion.turnFirst singlet := by
  refine ⟨?_, ?_⟩ <;> simp [Exclusion.turnFirst, swapJ, singlet]

end APFSib.ExchangeSector
