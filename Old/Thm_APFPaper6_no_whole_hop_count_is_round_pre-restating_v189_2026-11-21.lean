/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_no_whole_hop_count_is_round
title: On a grid of contexts no count of records in whole numbers is round: a finer square grid has the same diamond; no whole-number count is both round and straight; and none with the grid's quarter turn and mirror meets the parallelogram law, whatever the neighbours are
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_RoundCone; Def_APFPaper6_JointRecordOrder (AtMostHops);
 Thm_APFPaper5_K1_turn_on_a_pair (`no_whole_number_at_the_eighth`, pass 33: twice a square is a square only
 at nothing). Paper 0 v6.3.2:3476-3490 (the metric-emergence ladder; stage 4: "If --- and only if --- the
 squared germ satisfies the parallelogram identity on each linearized comparison sector"; "A calculation
 that uses them before the parallelogram certificate has been earned is an instance of smuggling").
 Paper 5 Supplement v7.33:294-298, as reported in the other seat's memo of pass 121 and not re-read here
 ("Nonnegative cost and finiteness do not imply the parallelogram identity").
consumes_inputs: none.
statement: (a_finer_square_grid_has_the_same_diamond) on a grid k times finer, k times the hops reach
 exactly what the hops reached. (the_diamond_count_is_straight, the_diamond_count_obeys_the_triangle,
 the_diamond_count_is_not_round, the_diamond_count_fails_the_parallelogram_law) the square grid's count
 scales along a line, is no more for a sum than for its parts, counts 5 for five along a row and 7 for
 three-and-four, and fails the parallelogram law at the two unit steps.
 (no_whole_hop_count_is_round_and_straight) no map from whole points to whole numbers is at once round
 (a point no further off as the crow flies takes no more), straight (k times a point takes k times as
 many) and positive at one step along a row. (no_whole_hop_count_meets_the_parallelogram_law) a map from
 whole points to whole numbers that reads the same after a quarter turn and after a mirror, and meets the
 parallelogram law at the two unit steps, is nothing at one step.
reading: the two general results do not mention neighbours. They hold for any arrangement of contexts on
 whole points and any rule for who records with whom. The reason is the one found twice before on this
 ledger: twice a square is not a square. So a square grid refined as often as one likes passes stages 1
 to 3 of Paper 0's ladder (its count is finite, straight and a diamond) and cannot pass stage 4.
not_claimed: that contexts stand on whole points; anything about a count that is not a whole number, or
 about counts that are round only on average or only in a limit that is not straight.
-/
import Definitions.Def_APFPaper6_RoundCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper5_K1_turn_on_a_pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.RoundCone

open APFPaper6.JointRecords

/-- Refining a square grid does not round the diamond. -/
theorem a_finer_square_grid_has_the_same_diamond (k n : ℤ) (hk : 0 < k) (a b : ℤ × ℤ) :
    AtMostHops (k * n) (k * a.1, k * a.2) (k * b.1, k * b.2) ↔ AtMostHops n a b := by
  unfold AtMostHops
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem the_diamond_count_is_straight (k : ℕ) (v : ℤ × ℤ) :
    hopCount ((k : ℤ) * v.1, (k : ℤ) * v.2) = k * hopCount v := by
  unfold hopCount
  dsimp only
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  ring

theorem the_diamond_count_obeys_the_triangle (v w : ℤ × ℤ) :
    hopCount (v.1 + w.1, v.2 + w.2) ≤ hopCount v + hopCount w := by
  unfold hopCount
  dsimp only
  have h1 := Int.natAbs_add_le v.1 w.1
  have h2 := Int.natAbs_add_le v.2 w.2
  omega

theorem the_diamond_count_is_not_round :
    sqLen ((5 : ℤ), (0 : ℤ)) = sqLen ((3 : ℤ), (4 : ℤ)) ∧ hopCount ((5 : ℤ), (0 : ℤ)) = 5 ∧
      hopCount ((3 : ℤ), (4 : ℤ)) = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sqLen
    norm_num
  · rfl
  · rfl

theorem the_diamond_count_fails_the_parallelogram_law :
    hopCount ((1 : ℤ), (1 : ℤ)) ^ 2 + hopCount ((1 : ℤ), (-1 : ℤ)) ^ 2 ≠
      2 * hopCount ((1 : ℤ), (0 : ℤ)) ^ 2 + 2 * hopCount ((0 : ℤ), (1 : ℤ)) ^ 2 := by
  decide

/-- No count of records in whole numbers is both round and straight. -/
theorem no_whole_hop_count_is_round_and_straight (d : ℤ × ℤ → ℕ)
    (hround : ∀ v w : ℤ × ℤ, sqLen v ≤ sqLen w → d v ≤ d w)
    (hstraight : ∀ (k : ℕ) (v : ℤ × ℤ), d ((k : ℤ) * v.1, (k : ℤ) * v.2) = k * d v)
    (hpos : 0 < d ((1 : ℤ), (0 : ℤ))) : False := by
  have hrow : ∀ n : ℕ, d ((n : ℤ), (0 : ℤ)) = n * d ((1 : ℤ), (0 : ℤ)) := by
    intro n
    have h := hstraight n ((1 : ℤ), (0 : ℤ))
    simpa using h
  have hslant : ∀ m : ℕ, d ((m : ℤ), (m : ℤ)) = m * d ((1 : ℤ), (1 : ℤ)) := by
    intro m
    have h := hstraight m ((1 : ℤ), (1 : ℤ))
    simpa using h
  have up : ∀ m n : ℕ, 2 * m ^ 2 ≤ n ^ 2 →
      m * d ((1 : ℤ), (1 : ℤ)) ≤ n * d ((1 : ℤ), (0 : ℤ)) := by
    intro m n h
    rw [← hslant, ← hrow]
    apply hround
    unfold sqLen
    dsimp only
    have h' : (2 * (m : ℤ) ^ 2) ≤ (n : ℤ) ^ 2 := by exact_mod_cast h
    nlinarith
  have down : ∀ m n : ℕ, n ^ 2 ≤ 2 * m ^ 2 →
      n * d ((1 : ℤ), (0 : ℤ)) ≤ m * d ((1 : ℤ), (1 : ℤ)) := by
    intro m n h
    rw [← hslant, ← hrow]
    apply hround
    unfold sqLen
    dsimp only
    have h' : (n : ℤ) ^ 2 ≤ 2 * (m : ℤ) ^ 2 := by exact_mod_cast h
    nlinarith
  generalize d ((1 : ℤ), (0 : ℤ)) = a at up down hpos
  generalize d ((1 : ℤ), (1 : ℤ)) = b at up down
  have hab : a ≤ b := by
    have h := down 1 1 (by norm_num)
    simpa using h
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast hpos
  have hb' : (0 : ℤ) < (b : ℤ) := by
    have : 0 < b := lt_of_lt_of_le hpos hab
    exact_mod_cast this
  have hsq : (0 : ℤ) ≤ ((b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2) ^ 2 := sq_nonneg _
  rcases Nat.lt_trichotomy (2 * a ^ 2) (b ^ 2) with h | h | h
  · have hz : (2 * (a : ℤ) ^ 2) < (b : ℤ) ^ 2 := by exact_mod_cast h
    have hcond : 2 * (2 * a * b) ^ 2 ≤ (b ^ 2 + 2 * a ^ 2) ^ 2 := by
      have : (2 * (2 * (a : ℤ) * b) ^ 2) ≤ ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2) ^ 2 := by nlinarith
      exact_mod_cast this
    have h1 := up (2 * a * b) (b ^ 2 + 2 * a ^ 2) hcond
    have h1' : (2 * (a : ℤ) * b) * b ≤ ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2) * a := by exact_mod_cast h1
    have hp := mul_pos ha' (sub_pos.mpr hz)
    nlinarith
  · have h2 : 2 * (a * a) = b * b := by
      rw [pow_two, pow_two] at h
      exact h
    have hb0 := APFPaper5.K1.no_whole_number_at_the_eighth b a h2
    omega
  · have hz : (b : ℤ) ^ 2 < 2 * (a : ℤ) ^ 2 := by exact_mod_cast h
    have hcond : (4 * a * b) ^ 2 ≤ 2 * (b ^ 2 + 2 * a ^ 2) ^ 2 := by
      have : ((4 * (a : ℤ) * b) ^ 2) ≤ 2 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2) ^ 2 := by nlinarith
      exact_mod_cast this
    have h1 := down (b ^ 2 + 2 * a ^ 2) (4 * a * b) hcond
    have h1' : (4 * (a : ℤ) * b) * a ≤ ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2) * b := by exact_mod_cast h1
    have hp := mul_pos hb' (sub_pos.mpr hz)
    nlinarith

/-- No count of records in whole numbers with the grid's symmetries meets the parallelogram law. -/
theorem no_whole_hop_count_meets_the_parallelogram_law (d : ℤ × ℤ → ℕ)
    (hturn : d ((0 : ℤ), (1 : ℤ)) = d ((1 : ℤ), (0 : ℤ)))
    (hmirror : d ((1 : ℤ), (-1 : ℤ)) = d ((1 : ℤ), (1 : ℤ)))
    (hpar : d ((1 : ℤ), (1 : ℤ)) ^ 2 + d ((1 : ℤ), (-1 : ℤ)) ^ 2 =
      2 * d ((1 : ℤ), (0 : ℤ)) ^ 2 + 2 * d ((0 : ℤ), (1 : ℤ)) ^ 2) :
    d ((1 : ℤ), (0 : ℤ)) = 0 := by
  rw [hturn, hmirror] at hpar
  generalize d ((1 : ℤ), (0 : ℤ)) = a at hpar ⊢
  generalize d ((1 : ℤ), (1 : ℤ)) = b at hpar
  have h2 : 2 * (a * a) = b * b := by nlinarith
  have hb := APFPaper5.K1.no_whole_number_at_the_eighth b a h2
  subst hb
  have h3 : a * a = 0 := by omega
  exact mul_self_eq_zero.mp h3

end APFPaper6.RoundCone
