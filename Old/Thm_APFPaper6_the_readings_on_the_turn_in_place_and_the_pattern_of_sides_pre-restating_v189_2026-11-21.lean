/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_readings_on_the_turn_in_place_and_the_pattern_of_sides
title: The readings on file, checked of the turn in place: it draws nothing, leaves every combination of sides held, erases nothing, and at one weight a place holds finitely many pairs; the eight sides do not tell the pairs apart; and the pattern of sides is carried by the turn and by nothing finer
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's RULING_hold_readings_2026-11-14 (Def_APFB02_HoldOnDistinctions:
 NothingDrawn, StillHeldAfter). The pull-back seat's records of the author's rulings of 2026-11-18: a
 process that keeps no record erases nothing held (14:37 HST); a context has finitely many held states
 and a continuum comes only through finer contexts (15:17 HST); what is held fixes which sides can be
 gained and never which of two (17:48 HST); and its memo of pass 134 for the reading of B02 as scoped at
 13:33 HST. Read as a search returned them, not in full. Its typed forms of those rulings are in files
 later than its bundle v53, were not on hand, and are NOT imported: they are said of words and
 continuation profiles, which the grid world does not have. Its Thm_APFPaper5_K2_hold_as_defined
 (nothingDrawn_of_isHold, stillHeldAfter_of_isHold), carried in pass 84, is imported. The staged papers
 and the codebank were searched for a weave or a band and nothing bearing on this was found.
status: PROVED of SUPPLIED data. Supplied: a side is the sign of a part (pass 83); a context is a place at
 one weight; what is read at a place is the pattern of sides. The author's picture of a weave is his
 picture and is not a ruling.
READ WITH Thm_APFPaper6_the_sides_of_the_parts_are_not_recorded_sides (same pass): the sides spoken of
 here are sides of what is held. They cannot be the sides of listed distinctions while the turn in place
 keeps no record. Every statement below is to be read so.
consumes_inputs: none.
statement:
 - (the_turn_in_place_draws_nothing, every_combination_of_sides_is_still_held_after_the_turn) the two
   readings of a hold adopted 2026-11-14 hold of the turn in place, by the spine path's own theorems.
 - (the_turn_in_place_sends_different_pairs_to_different_pairs, every_pair_is_the_turn_of_some_pair) the
   turn erases nothing and reaches every pair.
 - (the_turn_in_place_keeps_the_weight_of_a_pair, the_turn_in_place_keeps_a_pair_at_its_weight,
   at_one_weight_no_part_is_larger_than_the_weight, at_one_weight_there_are_finitely_many_pairs) the turn
   keeps the weight, and at one weight there are finitely many joined pairs.
 - (there_are_pairs_with_no_part_nought_without_end) with the weight left free there is no end of them.
 - (the_eight_sides_do_not_tell_the_pairs_apart) two different pairs have the same eight sides.
 - (the_pattern_after_the_turn_is_the_turn_of_the_pattern, every_pattern_is_the_pattern_of_some_pair,
   pairs_with_one_pattern_have_one_pattern_after_the_turn) the turn carries patterns to patterns.
 - (a_corner_of_a_way_does_not_act_on_patterns) a corner of a way does not: two pairs with one pattern
   come out of it on different sides.
 - (the_turn_of_patterns_is_a_hold_as_defined, the_turn_of_patterns_draws_nothing,
   every_combination_is_still_held_after_the_turn_of_patterns, patterns_read_alike_are_the_same,
   every_combination_of_sides_is_a_pattern, there_are_256_patterns) on patterns the turn is a hold as
   defined, the two readings hold, patterns read alike are the same, and there are 256 of them.
 - (no_pair_with_every_part_on_a_side_weighs_less_than_eight,
   at_the_least_weight_every_part_is_of_size_one, at_the_least_weight_the_sides_tell_the_pairs_apart)
   the least weight of a pair with no part nought is eight; there every part is of size one, and the
   eight sides do tell the pairs apart. So at the least weight the pairs are the patterns.
 - (two_turns_of_a_pattern_turn_every_side_over, four_turns_of_a_pattern_are_doing_nothing,
   the_turn_moves_every_pattern) two turns turn every side over, four are doing nothing, one moves every
   pattern.
not claimed: that a context is a place at one weight. That what is recorded at a place is its pattern of
 sides. That the turn in place keeps no record. Anything about a making: the grid world has none. The
 other seat's typed forms of the rulings of 2026-11-18. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_PatternOfSides
import Theorems.Thm_APFPaper6_the_turn_in_place_is_a_hold_as_the_spine_defines_one
import Theorems.Thm_APFPaper5_K2_hold_as_defined
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper5.K1 APFPaper5.K2

namespace APFPaper6.TurnRule3

/-- The first reading of a hold (2026-11-14): the turn in place draws nothing. -/
theorem the_turn_in_place_draws_nothing : APFB02.NothingDrawn sideOfPart turnSided :=
  nothingDrawn_of_isHold sideOfPart weightTable turnSided turnPerm turnFlip
    the_turn_in_place_is_a_hold_as_defined

/-- The second reading of a hold (2026-11-14): every combination of sides is still held after it. -/
theorem every_combination_of_sides_is_still_held_after_the_turn :
    APFB02.StillHeldAfter sideOfPart turnSided :=
  stillHeldAfter_of_isHold sideOfPart weightTable turnSided turnPerm turnFlip
    the_turn_in_place_is_a_hold_as_defined every_combination_of_sides_is_held

/-- The turn in place erases nothing: different pairs go to different pairs. -/
theorem the_turn_in_place_sends_different_pairs_to_different_pairs :
    Function.Injective turnSided := by
  intro a b h
  have h3 : turnSided (turnSided (turnSided (turnSided a))) =
      turnSided (turnSided (turnSided (turnSided b))) := by rw [h]
  rwa [four_turns_in_place_are_doing_nothing, four_turns_in_place_are_doing_nothing] at h3

/-- Every pair is the turn of some pair. -/
theorem every_pair_is_the_turn_of_some_pair : Function.Surjective turnSided :=
  fun b => ⟨turnSided (turnSided (turnSided b)), four_turns_in_place_are_doing_nothing b⟩

/-- The turn in place keeps the weight of a joined pair. -/
theorem the_turn_in_place_keeps_the_weight_of_a_pair (ψ : Num4 × Num4) :
    pairWeight (pairTurnInPlace ψ) = pairWeight ψ := by
  rw [the_turn_in_place_written_out]
  simp only [pairWeight, weight]
  ring

/-- So it keeps a pair among the pairs of its weight. -/
theorem the_turn_in_place_keeps_a_pair_at_its_weight (n : ℤ) (ψ : Num4 × Num4)
    (h : ψ ∈ pairsOfWeight n) : pairTurnInPlace ψ ∈ pairsOfWeight n := by
  show pairWeight (pairTurnInPlace ψ) = n
  rw [the_turn_in_place_keeps_the_weight_of_a_pair]
  exact h

/-- A whole number whose square is at most n lies between minus n and n. -/
theorem a_whole_number_is_no_larger_than_its_square (a n : ℤ) (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  have h1 := Int.le_self_sq a
  have h2 := Int.le_self_sq (-a)
  have h3 : (-a) ^ 2 = a ^ 2 := by ring
  constructor <;> linarith

/-- At one weight no part of a pair is larger in size than the weight. -/
theorem at_one_weight_no_part_is_larger_than_the_weight (n : ℤ) (ψ : Num4 × Num4)
    (h : ψ ∈ pairsOfWeight n) :
    (-n ≤ ψ.1.r ∧ ψ.1.r ≤ n) ∧ (-n ≤ ψ.1.x ∧ ψ.1.x ≤ n) ∧ (-n ≤ ψ.1.y ∧ ψ.1.y ≤ n) ∧
      (-n ≤ ψ.1.z ∧ ψ.1.z ≤ n) ∧ (-n ≤ ψ.2.r ∧ ψ.2.r ≤ n) ∧ (-n ≤ ψ.2.x ∧ ψ.2.x ≤ n) ∧
      (-n ≤ ψ.2.y ∧ ψ.2.y ≤ n) ∧ (-n ≤ ψ.2.z ∧ ψ.2.z ≤ n) := by
  have hw : ψ.1.r ^ 2 + ψ.1.x ^ 2 + ψ.1.y ^ 2 + ψ.1.z ^ 2 +
      (ψ.2.r ^ 2 + ψ.2.x ^ 2 + ψ.2.y ^ 2 + ψ.2.z ^ 2) = n := h
  have p1 := sq_nonneg ψ.1.r
  have p2 := sq_nonneg ψ.1.x
  have p3 := sq_nonneg ψ.1.y
  have p4 := sq_nonneg ψ.1.z
  have p5 := sq_nonneg ψ.2.r
  have p6 := sq_nonneg ψ.2.x
  have p7 := sq_nonneg ψ.2.y
  have p8 := sq_nonneg ψ.2.z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact a_whole_number_is_no_larger_than_its_square _ n (by linarith)

/-- At one weight there are finitely many joined pairs. -/
theorem at_one_weight_there_are_finitely_many_pairs (n : ℤ) : (pairsOfWeight n).Finite := by
  refine Set.Finite.subset
    (Set.Finite.image (gridPair n ((2 * n).toNat + 1)) Set.finite_univ) ?_
  intro ψ hψ
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨k1, k2⟩⟩ :=
    at_one_weight_no_part_is_larger_than_the_weight n ψ hψ
  refine ⟨![⟨(ψ.1.r + n).toNat, by omega⟩, ⟨(ψ.1.x + n).toNat, by omega⟩,
    ⟨(ψ.1.y + n).toNat, by omega⟩, ⟨(ψ.1.z + n).toNat, by omega⟩, ⟨(ψ.2.r + n).toNat, by omega⟩,
    ⟨(ψ.2.x + n).toNat, by omega⟩, ⟨(ψ.2.y + n).toNat, by omega⟩, ⟨(ψ.2.z + n).toNat, by omega⟩],
    Set.mem_univ _, ?_⟩
  ext <;> simp [gridPair] <;> omega

/-- With the weight left free there is no end of joined pairs with no part nought. -/
theorem there_are_pairs_with_no_part_nought_without_end : Infinite SidedPair := by
  refine Infinite.of_injective (fun k : ℕ =>
    (⟨((⟨(k : ℤ) + 1, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩ : SidedPair)) ?_
  intro j k h
  have h2 := congrArg (fun x : SidedPair => x.1.1.r) h
  simp only at h2
  omega

/-- The eight sides do not tell the joined pairs apart: two different pairs have the same pattern. -/
theorem the_eight_sides_do_not_tell_the_pairs_apart :
    ∃ ψ φ : SidedPair, patternOf ψ = patternOf φ ∧ ψ ≠ φ := by
  refine ⟨⟨((⟨2, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by unfold EveryPartOnASide; decide⟩,
    ⟨((⟨1, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by unfold EveryPartOnASide; decide⟩, ?_, ?_⟩
  · funext i
    fin_cases i <;> decide
  · intro h
    have h2 := congrArg (fun x : SidedPair => x.1.1.r) h
    simp at h2

/-- The pattern after the turn in place is the turn of the pattern. -/
theorem the_pattern_after_the_turn_is_the_turn_of_the_pattern (ψ : SidedPair) :
    patternOf (turnSided ψ) = turnPattern (patternOf ψ) :=
  funext fun i => the_turn_in_place_rearranges_the_sides i ψ

/-- Every pattern of sides is the pattern of some joined pair. -/
theorem every_pattern_is_the_pattern_of_some_pair : Function.Surjective patternOf := by
  intro v
  obtain ⟨x, hx⟩ := every_combination_of_sides_is_held Finset.univ v
  exact ⟨x, funext fun i => hx i (Finset.mem_univ i)⟩

/-- Pairs with one pattern have one pattern after the turn. -/
theorem pairs_with_one_pattern_have_one_pattern_after_the_turn (ψ φ : SidedPair)
    (h : patternOf ψ = patternOf φ) : patternOf (turnSided ψ) = patternOf (turnSided φ) := by
  rw [the_pattern_after_the_turn_is_the_turn_of_the_pattern,
    the_pattern_after_the_turn_is_the_turn_of_the_pattern, h]

/-- A corner of a way (minus one and its axis, about the first axis) does not act on patterns: two pairs
with one pattern whose first parts come out of it on different sides. -/
theorem a_corner_of_a_way_does_not_act_on_patterns :
    ∃ ψ φ : SidedPair, patternOf ψ = patternOf φ ∧
      decide (0 < (qmul (⟨-1, -1, 0, 0⟩ : Num4) ψ.1.1).r) ≠
        decide (0 < (qmul (⟨-1, -1, 0, 0⟩ : Num4) φ.1.1).r) := by
  refine ⟨⟨((⟨2, 1, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by unfold EveryPartOnASide; decide⟩,
    ⟨((⟨1, 2, 1, 1⟩ : Num4), (⟨1, 1, 1, 1⟩ : Num4)), by unfold EveryPartOnASide; decide⟩, ?_, ?_⟩
  · funext i
    fin_cases i <;> decide
  · decide

/-- On patterns the turn is a hold as the spine path's K2 defines one. -/
theorem the_turn_of_patterns_is_a_hold_as_defined :
    IsHold readPattern (id : Fin 8 → Fin 8) weightTable turnPattern turnPerm turnFlip :=
  ⟨fun _ _ => rfl, the_turn_keeps_the_table_of_the_weight⟩

/-- On patterns the turn draws nothing. -/
theorem the_turn_of_patterns_draws_nothing : APFB02.NothingDrawn readPattern turnPattern :=
  nothingDrawn_of_isHold readPattern weightTable turnPattern turnPerm turnFlip
    the_turn_of_patterns_is_a_hold_as_defined

/-- Every combination of sides is a pattern. -/
theorem every_combination_of_sides_is_a_pattern : APFB02.EveryCombinationHeld readPattern :=
  fun _ v => ⟨v, fun _ _ => rfl⟩

/-- On patterns every combination of sides is still held after the turn. -/
theorem every_combination_is_still_held_after_the_turn_of_patterns :
    APFB02.StillHeldAfter readPattern turnPattern :=
  stillHeldAfter_of_isHold readPattern weightTable turnPattern turnPerm turnFlip
    the_turn_of_patterns_is_a_hold_as_defined every_combination_of_sides_is_a_pattern

/-- Patterns read alike are the same pattern. -/
theorem patterns_read_alike_are_the_same (v w : Fin 8 → Bool)
    (h : ∀ i, readPattern i v = readPattern i w) : v = w :=
  funext h

/-- There are 256 patterns of eight sides. -/
theorem there_are_256_patterns : Fintype.card (Fin 8 → Bool) = 256 := by
  simp

/-- Two turns of a pattern turn every side over. -/
theorem two_turns_of_a_pattern_turn_every_side_over (v : Fin 8 → Bool) :
    turnPattern (turnPattern v) = fun i => !v i := by
  have h1 : ∀ i : Fin 8, xor (turnFlip i) (turnFlip (turnPerm i)) = true := by decide
  have h2 : ∀ i : Fin 8, turnPerm (turnPerm i) = i := by decide
  funext i
  show xor (turnFlip i) (xor (turnFlip (turnPerm i)) (v (turnPerm (turnPerm i)))) = !v i
  rw [h2, ← Bool.xor_assoc, h1, Bool.true_xor]

/-- Four turns of a pattern are doing nothing. -/
theorem four_turns_of_a_pattern_are_doing_nothing (v : Fin 8 → Bool) :
    turnPattern (turnPattern (turnPattern (turnPattern v))) = v := by
  rw [two_turns_of_a_pattern_turn_every_side_over, two_turns_of_a_pattern_turn_every_side_over]
  funext i
  simp

/-- The turn moves every pattern. -/
theorem the_turn_moves_every_pattern (v : Fin 8 → Bool) : turnPattern v ≠ v := by
  intro h
  have h2 : turnPattern (turnPattern v) = v := by rw [h, h]
  rw [two_turns_of_a_pattern_turn_every_side_over] at h2
  have h0 := congrFun h2 0
  cases hv : v 0 <;> simp [hv] at h0

/-- The square of a whole number that is not nought is at least one. -/
theorem the_square_of_a_number_not_nought_is_at_least_one (a : ℤ) (h : a ≠ 0) : 1 ≤ a ^ 2 := by
  rcases lt_or_gt_of_ne h with h' | h' <;> nlinarith

/-- A whole number that is not nought and whose square is at most one is one or minus one. -/
theorem a_number_not_nought_of_square_at_most_one_is_of_size_one (a : ℤ) (h : a ≠ 0)
    (h2 : a ^ 2 ≤ 1) : a = 1 ∨ a = -1 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · right
    have : -1 ≤ a := by nlinarith
    omega
  · left
    have : a ≤ 1 := by nlinarith
    omega

/-- No joined pair with no part nought weighs less than eight. -/
theorem no_pair_with_every_part_on_a_side_weighs_less_than_eight (ψ : SidedPair) :
    8 ≤ pairWeight ψ.1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ψ.2
  have q0 := the_square_of_a_number_not_nought_is_at_least_one _ h0
  have q1 := the_square_of_a_number_not_nought_is_at_least_one _ h1
  have q2 := the_square_of_a_number_not_nought_is_at_least_one _ h2
  have q3 := the_square_of_a_number_not_nought_is_at_least_one _ h3
  have q4 := the_square_of_a_number_not_nought_is_at_least_one _ h4
  have q5 := the_square_of_a_number_not_nought_is_at_least_one _ h5
  have q6 := the_square_of_a_number_not_nought_is_at_least_one _ h6
  have q7 := the_square_of_a_number_not_nought_is_at_least_one _ h7
  show 8 ≤ ψ.1.1.r ^ 2 + ψ.1.1.x ^ 2 + ψ.1.1.y ^ 2 + ψ.1.1.z ^ 2 +
    (ψ.1.2.r ^ 2 + ψ.1.2.x ^ 2 + ψ.1.2.y ^ 2 + ψ.1.2.z ^ 2)
  linarith

/-- At the least weight every part is of size one. -/
theorem at_the_least_weight_every_part_is_of_size_one (ψ : SidedPair) (hw : pairWeight ψ.1 = 8) :
    (ψ.1.1.r = 1 ∨ ψ.1.1.r = -1) ∧ (ψ.1.1.x = 1 ∨ ψ.1.1.x = -1) ∧ (ψ.1.1.y = 1 ∨ ψ.1.1.y = -1) ∧
      (ψ.1.1.z = 1 ∨ ψ.1.1.z = -1) ∧ (ψ.1.2.r = 1 ∨ ψ.1.2.r = -1) ∧ (ψ.1.2.x = 1 ∨ ψ.1.2.x = -1) ∧
      (ψ.1.2.y = 1 ∨ ψ.1.2.y = -1) ∧ (ψ.1.2.z = 1 ∨ ψ.1.2.z = -1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ψ.2
  have q0 := the_square_of_a_number_not_nought_is_at_least_one _ h0
  have q1 := the_square_of_a_number_not_nought_is_at_least_one _ h1
  have q2 := the_square_of_a_number_not_nought_is_at_least_one _ h2
  have q3 := the_square_of_a_number_not_nought_is_at_least_one _ h3
  have q4 := the_square_of_a_number_not_nought_is_at_least_one _ h4
  have q5 := the_square_of_a_number_not_nought_is_at_least_one _ h5
  have q6 := the_square_of_a_number_not_nought_is_at_least_one _ h6
  have q7 := the_square_of_a_number_not_nought_is_at_least_one _ h7
  have hw' : ψ.1.1.r ^ 2 + ψ.1.1.x ^ 2 + ψ.1.1.y ^ 2 + ψ.1.1.z ^ 2 +
    (ψ.1.2.r ^ 2 + ψ.1.2.x ^ 2 + ψ.1.2.y ^ 2 + ψ.1.2.z ^ 2) = 8 := hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h0 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h1 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h2 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h3 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h4 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h5 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h6 (by linarith)
  · exact a_number_not_nought_of_square_at_most_one_is_of_size_one _ h7 (by linarith)

/-- Two whole numbers of size one on one side are the same. -/
theorem two_numbers_of_size_one_on_one_side_are_the_same (a b : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (h : decide (0 < a) = decide (0 < b)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at h ⊢

/-- At the least weight the eight sides do tell the pairs apart: two pairs of weight eight with one
pattern are the same pair. -/
theorem at_the_least_weight_the_sides_tell_the_pairs_apart (ψ φ : SidedPair)
    (hψ : pairWeight ψ.1 = 8) (hφ : pairWeight φ.1 = 8) (h : patternOf ψ = patternOf φ) : ψ = φ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := at_the_least_weight_every_part_is_of_size_one ψ hψ
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := at_the_least_weight_every_part_is_of_size_one φ hφ
  have s0 : decide (0 < ψ.1.1.r) = decide (0 < φ.1.1.r) := congrFun h 0
  have s1 : decide (0 < ψ.1.1.x) = decide (0 < φ.1.1.x) := congrFun h 1
  have s2 : decide (0 < ψ.1.1.y) = decide (0 < φ.1.1.y) := congrFun h 2
  have s3 : decide (0 < ψ.1.1.z) = decide (0 < φ.1.1.z) := congrFun h 3
  have s4 : decide (0 < ψ.1.2.r) = decide (0 < φ.1.2.r) := congrFun h 4
  have s5 : decide (0 < ψ.1.2.x) = decide (0 < φ.1.2.x) := congrFun h 5
  have s6 : decide (0 < ψ.1.2.y) = decide (0 < φ.1.2.y) := congrFun h 6
  have s7 : decide (0 < ψ.1.2.z) = decide (0 < φ.1.2.z) := congrFun h 7
  apply Subtype.ext
  ext
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a0 b0 s0
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a1 b1 s1
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a2 b2 s2
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a3 b3 s3
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a4 b4 s4
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a5 b5 s5
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a6 b6 s6
  · exact two_numbers_of_size_one_on_one_side_are_the_same _ _ a7 b7 s7

end APFPaper6.TurnRule3
