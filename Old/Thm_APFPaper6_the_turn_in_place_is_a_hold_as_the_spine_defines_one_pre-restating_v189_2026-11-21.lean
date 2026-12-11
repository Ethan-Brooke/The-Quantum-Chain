/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_turn_in_place_is_a_hold_as_the_spine_defines_one
title: Read on the sides of its eight parts, the full quarter turn in place is a hold as the spine path's K2 defines one; a part turn is not; and K2's score through a hold does not count sides
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper5_K2_Hold (IsHold) and Def_APFPaper5_K2_HoldScore
 (RearrangesFamily, KeepsTable, heldAfter, holdScore), its bundle v53, sha256 2633906a... and b8b200b2...,
 carried into this tree with their bytes unchanged and imported here. Its Thm_APFPaper5_K2_hold_as_defined
 and Thm_APFPaper5_K2_quarter_turns_are_holds were read and are NOT imported. This seat's
 Def_APFPaper6_JoinedHands (pass 77), Thm_APFPaper6_between_a_way_and_a_hold (pass 78),
 Def_APFPaper5_K1_MarkTable (tableForm), Def_APFB02_EachTakesBothSides (EveryCombinationHeld). Paper 5
 Supplement v7.33:396-420 (the score with a process in the channel; orientation closure) and 3042-3048
 (K2). Codebank apf/hold_cost_dominance.py:36 and apf/commutative_no_unresolved_hold.py:18 (its hold is
 not identified with K2's, nor with this turn).
status: PROVED of SUPPLIED data. The grid world's joining is a candidate of this seat's (pass 77). The
 reading of a side as the sign of a part is this seat's. The table of the weight is this seat's choice;
 K1's table of the grid world is not built. Nothing here is derived from a declared input.
consumes_inputs: none.
statement:
 - (a_cycle_and_then_the_turn_in_place) the joining at the full quarter turn is a cycle on each number and
   then the turn in place.
 - (the_turn_in_place_written_out, each_part_after_the_turn_is_one_part_before_on_one_side_or_the_other)
   the turn in place sends each of the eight parts to one other part, turned over or not.
 - (the_turn_in_place_rearranges_the_sides) so on the joined pairs with no part nought it rearranges the
   eight sides by a permutation, each on one side or the other: K2's first clause.
 - (the_turn_keeps_the_table_of_the_weight, a_table_that_prices_a_part_and_the_part_it_reads_differently_
   is_not_kept) the rearrangement keeps the table of the weight, and keeps no table that prices a part
   and the part it reads differently: K2's second clause, and where it binds.
 - (the_turn_in_place_is_a_hold_as_defined, the_turn_in_place_is_a_hold_against_every_table_it_keeps) the
   turn in place is a hold as defined.
 - (two_turns_in_place_turn_every_part_over, four_turns_in_place_are_doing_nothing,
   the_turn_in_place_moves_every_state) two turns turn every part over, four are doing nothing, and one
   moves every state.
 - (every_combination_of_sides_is_held) every combination of the eight sides is held by some joined pair.
 - (the_form_of_the_table_of_the_weight_is_the_weight) the form of that table at a pair is its weight.
 - (sides_before_a_part_turn_do_not_fix_the_sides_after, no_rule_on_the_sides_gives_the_side_after_a_part_
   turn) two pairs with the same eight sides have different sides after a part turn. So a part turn is no
   rearrangement of sides, and no rule on sides at all.
 - (a_pair_and_its_turn_have_no_overlap, the_score_through_the_hold_does_not_count_sides) with sides
   counted, a pair and its turn score nought; K2's score through the hold, read on the same eight parts,
   is in general not nought.
 - (the_score_of_two_pairs_is_kept_when_both_are_turned) the score of two pairs is kept when both turn.
 - (with_sides_counted_reversing_the_two_ends_is_the_turn_undone) with sides counted, the score through
   the turn with the two ends reversed is the score through three more turns: the form of Paper 5
   Supplement v7.33:410-420, for this turn and this table.
 - helpers: no_part_of_a_sided_pair_is_nought, the_side_of_a_number_turned_over,
   each_part_after_two_turns_is_itself_turned_over, the_table_of_the_weight_scores_part_by_part.
not claimed: that a side of one of the foundation's distinctions is the sign of a part. That the table of
 the weight is K1's table. That any word of the foundation runs as this turn. That the turn in place with
 a cycle is a hold. Anything about what the turn bills. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_SidesOfAJoinedPair
import Definitions.Def_APFPaper5_K2_Hold
import Definitions.Def_APFB02_EachTakesBothSides
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper5.K1 APFPaper5.K2

namespace APFPaper6.TurnRule3

/-- The joining at the full quarter turn is a cycle on each number and then the turn in place. -/
theorem a_cycle_and_then_the_turn_in_place (A B : Num4) (ψ : Num4 × Num4) :
    joinPair 0 1 A B ψ = pairTurnInPlace (qmul A ψ.1, qmul B ψ.2) := by
  ext <;> simp only [pairTurnInPlace, joinPair, qmul, nadd, nscale] <;> ring

/-- The turn in place, part by part. -/
theorem the_turn_in_place_written_out (ψ : Num4 × Num4) :
    pairTurnInPlace ψ =
      ((⟨-ψ.2.z, -ψ.2.y, ψ.2.x, ψ.2.r⟩ : Num4), (⟨-ψ.1.z, -ψ.1.y, ψ.1.x, ψ.1.r⟩ : Num4)) := by
  ext <;> simp only [pairTurnInPlace, joinPair, qmul, nadd, nscale] <;> ring

/-- Each part after the turn is one part before, turned over or not. -/
theorem each_part_after_the_turn_is_one_part_before_on_one_side_or_the_other (ψ : Num4 × Num4)
    (i : Fin 8) :
    pairPart i (pairTurnInPlace ψ) = (if turnFlip i then -1 else 1) * pairPart (turnPerm i) ψ := by
  rw [the_turn_in_place_written_out]
  fin_cases i <;> simp [pairPart, turnFlip, turnPerm]

/-- No part of a joined pair with every part on a side is nought. -/
theorem no_part_of_a_sided_pair_is_nought (ψ : SidedPair) (i : Fin 8) : pairPart i ψ.1 ≠ 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ψ.2
  fin_cases i <;> simp [pairPart] <;> assumption

/-- A whole number that is not nought, turned over, is on the other side. -/
theorem the_side_of_a_number_turned_over (p : ℤ) (hp : p ≠ 0) :
    decide (0 < -p) = !decide (0 < p) := by
  by_cases h : 0 < p
  · simp [h]
    omega
  · simp [h]
    omega

/-- K2's first clause: on the joined pairs with no part nought, the turn in place rearranges the eight
sides by a permutation, each on one side or the other. -/
theorem the_turn_in_place_rearranges_the_sides :
    RearrangesFamily sideOfPart (id : Fin 8 → Fin 8) turnSided (turnPerm : Fin 8 → Fin 8) turnFlip := by
  intro i ψ
  have hp := each_part_after_the_turn_is_one_part_before_on_one_side_or_the_other ψ.1 i
  have hne := no_part_of_a_sided_pair_is_nought ψ (turnPerm i)
  show decide (0 < pairPart i (pairTurnInPlace ψ.1)) =
    xor (turnFlip i) (decide (0 < pairPart (turnPerm i) ψ.1))
  rw [hp]
  cases turnFlip i
  · simp
  · rw [show (if true = true then (-1 : ℤ) else 1) * pairPart (turnPerm i) ψ.1 =
      -pairPart (turnPerm i) ψ.1 by simp, the_side_of_a_number_turned_over _ hne]
    simp

/-- K2's second clause for the table of the weight. -/
theorem the_turn_keeps_the_table_of_the_weight :
    KeepsTable weightTable (turnPerm : Fin 8 → Fin 8) := by
  intro a b
  simp [weightTable]

/-- Where the second clause binds: a table that prices a part and the part it reads differently is not
kept. -/
theorem a_table_that_prices_a_part_and_the_part_it_reads_differently_is_not_kept
    (G : Fin 8 → Fin 8 → ℝ) (i : Fin 8) (h : G (turnPerm i) (turnPerm i) ≠ G i i) :
    ¬ KeepsTable G (turnPerm : Fin 8 → Fin 8) :=
  fun hk => h (hk i i)

/-- The turn in place is a hold as the spine path's K2 defines one, against the table of the weight. -/
theorem the_turn_in_place_is_a_hold_as_defined :
    IsHold sideOfPart (id : Fin 8 → Fin 8) weightTable turnSided turnPerm turnFlip :=
  ⟨the_turn_in_place_rearranges_the_sides, the_turn_keeps_the_table_of_the_weight⟩

/-- And against every table its rearrangement keeps. -/
theorem the_turn_in_place_is_a_hold_against_every_table_it_keeps (G : Fin 8 → Fin 8 → ℝ)
    (hG : KeepsTable G (turnPerm : Fin 8 → Fin 8)) :
    IsHold sideOfPart (id : Fin 8 → Fin 8) G turnSided turnPerm turnFlip :=
  ⟨the_turn_in_place_rearranges_the_sides, hG⟩

/-- Each part after two turns in place is itself, turned over. -/
theorem each_part_after_two_turns_is_itself_turned_over (ψ : Num4 × Num4) (i : Fin 8) :
    pairPart i (pairTurnInPlace (pairTurnInPlace ψ)) = -pairPart i ψ := by
  rw [the_turn_in_place_written_out, the_turn_in_place_written_out]
  fin_cases i <;> simp [pairPart]

/-- Two turns in place turn every part over. -/
theorem two_turns_in_place_turn_every_part_over :
    RearrangesFamily sideOfPart (id : Fin 8 → Fin 8) (turnSided ∘ turnSided) id (fun _ => true) := by
  intro i ψ
  show decide (0 < pairPart i (pairTurnInPlace (pairTurnInPlace ψ.1))) =
    xor true (decide (0 < pairPart i ψ.1))
  rw [each_part_after_two_turns_is_itself_turned_over,
    the_side_of_a_number_turned_over _ (no_part_of_a_sided_pair_is_nought ψ i)]
  simp

/-- Four turns in place are doing nothing. -/
theorem four_turns_in_place_are_doing_nothing (ψ : SidedPair) :
    turnSided (turnSided (turnSided (turnSided ψ))) = ψ := by
  apply Subtype.ext
  show pairTurnInPlace (pairTurnInPlace (pairTurnInPlace (pairTurnInPlace ψ.1))) = ψ.1
  simp only [the_turn_in_place_written_out, neg_neg]

/-- The turn in place moves every state. -/
theorem the_turn_in_place_moves_every_state (ψ : SidedPair) : turnSided ψ ≠ ψ := by
  intro h
  have h' : pairTurnInPlace ψ.1 = ψ.1 := congrArg Subtype.val h
  rw [the_turn_in_place_written_out] at h'
  have e1 : -ψ.1.2.z = ψ.1.1.r := congrArg (fun q : Num4 × Num4 => q.1.r) h'
  have e2 : ψ.1.1.r = ψ.1.2.z := congrArg (fun q : Num4 × Num4 => q.2.z) h'
  obtain ⟨h0, -⟩ := ψ.2
  omega

/-- Every combination of the eight sides is held by some joined pair with no part nought. -/
theorem every_combination_of_sides_is_held : APFB02.EveryCombinationHeld sideOfPart := by
  intro S v
  refine ⟨⟨((⟨if v 0 then 1 else -1, if v 1 then 1 else -1, if v 2 then 1 else -1,
      if v 3 then 1 else -1⟩ : Num4), (⟨if v 4 then 1 else -1, if v 5 then 1 else -1,
      if v 6 then 1 else -1, if v 7 then 1 else -1⟩ : Num4)), ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> split_ifs <;> decide
  · intro e _
    show decide (0 < pairPart e _) = v e
    fin_cases e <;> simp [pairPart] <;> cases v _ <;> simp

/-- The table of the weight scores two lists of eight numbers part by part. -/
theorem the_table_of_the_weight_scores_part_by_part (x y : Fin 8 → ℝ) :
    tableForm weightTable x y = ∑ i, x i * y i := by
  simp [tableForm, weightTable]

/-- The form of the table of the weight at a joined pair is the weight of the pair. -/
theorem the_form_of_the_table_of_the_weight_is_the_weight (ψ : Num4 × Num4) :
    tableForm weightTable (partsReal ψ) (partsReal ψ) = ((weight ψ.1 + weight ψ.2 : ℤ) : ℝ) := by
  rw [the_table_of_the_weight_scores_part_by_part, Fin.sum_univ_eight]
  simp [partsReal, pairPart, weight]
  ring

/-- Two joined pairs with the same eight sides, whose first parts are on different sides after a part
turn. -/
theorem sides_before_a_part_turn_do_not_fix_the_sides_after :
    ∃ ψ φ : SidedPair, (∀ i, sideOfPart i ψ = sideOfPart i φ) ∧
      decide (0 < pairPart 0 (partTurn ψ.1)) ≠ decide (0 < pairPart 0 (partTurn φ.1)) := by
  refine ⟨⟨((⟨2, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by unfold EveryPartOnASide; decide⟩,
    ⟨((⟨1, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 2⟩ : Num4)), by unfold EveryPartOnASide; decide⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · decide

/-- So no rule on the eight sides gives the side of the first part after a part turn. -/
theorem no_rule_on_the_sides_gives_the_side_after_a_part_turn :
    ¬ ∃ f : (Fin 8 → Bool) → Bool, ∀ ψ : SidedPair,
      decide (0 < pairPart 0 (partTurn ψ.1)) = f (fun i => sideOfPart i ψ) := by
  rintro ⟨f, hf⟩
  obtain ⟨ψ, φ, hsame, hne⟩ := sides_before_a_part_turn_do_not_fix_the_sides_after
  apply hne
  rw [hf ψ, hf φ]
  congr 1
  funext i
  exact hsame i

/-- With sides counted, a joined pair and its turn score nought. -/
theorem a_pair_and_its_turn_have_no_overlap (ψ : Num4 × Num4) :
    tableForm weightTable (partsReal (pairTurnInPlace ψ)) (partsReal ψ) = 0 := by
  rw [the_table_of_the_weight_scores_part_by_part, Fin.sum_univ_eight,
    the_turn_in_place_written_out]
  simp [partsReal, pairPart]
  ring

/-- K2's score through the hold, read on the same eight parts: sides are not counted, and it is twice the
sum of the four products of a part and the part it reads. -/
theorem the_score_through_the_hold_does_not_count_sides (ψ : Num4 × Num4) :
    holdScore weightTable (turnPerm : Fin 8 → Fin 8) (partsReal ψ) (partsReal ψ) =
      2 * ((ψ.1.r * ψ.2.z + ψ.1.x * ψ.2.y + ψ.1.y * ψ.2.x + ψ.1.z * ψ.2.r : ℤ) : ℝ) := by
  unfold holdScore
  rw [the_table_of_the_weight_scores_part_by_part, Fin.sum_univ_eight]
  simp [heldAfter, partsReal, pairPart, turnPerm]
  ring

/-- The score of two joined pairs is kept when both are turned. -/
theorem the_score_of_two_pairs_is_kept_when_both_are_turned (ψ φ : Num4 × Num4) :
    tableForm weightTable (partsReal (pairTurnInPlace ψ)) (partsReal (pairTurnInPlace φ)) =
      tableForm weightTable (partsReal ψ) (partsReal φ) := by
  rw [the_table_of_the_weight_scores_part_by_part, the_table_of_the_weight_scores_part_by_part,
    Fin.sum_univ_eight, Fin.sum_univ_eight, the_turn_in_place_written_out,
    the_turn_in_place_written_out]
  simp [partsReal, pairPart]
  ring

/-- With sides counted, reversing the two ends of a score through the turn is the score through the turn
undone (three more turns): Paper 5's orientation closure, for this turn and the table of the weight. -/
theorem with_sides_counted_reversing_the_two_ends_is_the_turn_undone (ψ φ : Num4 × Num4) :
    tableForm weightTable (partsReal (pairTurnInPlace ψ)) (partsReal φ) =
      tableForm weightTable (partsReal (pairTurnInPlace (pairTurnInPlace (pairTurnInPlace φ)))) (partsReal ψ) := by
  rw [the_table_of_the_weight_scores_part_by_part, the_table_of_the_weight_scores_part_by_part,
    Fin.sum_univ_eight, Fin.sum_univ_eight]
  simp only [the_turn_in_place_written_out]
  simp [partsReal, pairPart]
  ring

end APFPaper6.TurnRule3
