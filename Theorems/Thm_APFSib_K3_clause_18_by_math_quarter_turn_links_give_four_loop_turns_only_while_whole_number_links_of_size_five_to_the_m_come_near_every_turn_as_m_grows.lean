/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K3_clause_18_by_math_quarter_turn_links_give_four_loop_turns_only_while_whole_number_links_of_size_five_to_the_m_come_near_every_turn_as_m_grows
title: K3's clause 18 (connected effective holonomy), by math, read to any fineness. In the quarter-turn one world every loop's turn is a power of i, so none comes nearer than one half to the eighth turn, and the clause cannot be met there at any fineness below that. With links that carry whole-number turns of size five to the m (m three-four-five turns, either way), every such link has that one size, and as m grows they come near every turn
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 12:04 Pacific: "Proceed", to this seat's next item (clause 18:
 whether the grid forces links finer than a quarter turn). This seat's PLAN of 11:08 and its K3 file of 11:20.
 The builder's passes 238 and 240 (loop counts in quarter turns) and 245 (a loop count not nought is needed where
 states are read). The rulings of 2026-11-14 and 2026-11-18 on a continuum only through a family of finer
 resolutions. Paper 5 Supplement v7.33, line 59 ("coherent path connectedness gives the connected branch").
status: Ordinary mathematics about the quarter turn, the eighth turn and the Gaussian integers 3 + 4i and 3 - 4i.
 No declared input is used. No world with finer links is built here; whether to build one is the author's call.
statement: in words.
 1. No power of i comes nearer than one half to the eighth turn: the square of the distance is more than a
    quarter.
 2. Three plus four i and three minus four i each have size five; so at level m every product of m
    three-four-five turns, some one way and the rest the other, has size five to the m.
 3. The inverse of the three-four-five turn is three minus four i over five.
 4. For every turn and every fineness there is a level m at which m three-four-five turns one way, of size five
    to the m, over five to the m, come nearer that turn than the fineness.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or clause 18, is discharged.
-/
import Theorems.Thm_APFSib_K3_clauses_16_17_19_and_20_read_to_any_fineness_no_word_of_the_one_world_reverses_the_common_quarter_turn_and_the_three_four_five_turn_fills_the_circle_faithfully_with_first_order_i

set_option autoImplicit false
open Complex APFSib.ThreeFourFive

namespace APFSib.Circle

/-- Clause 18 in the quarter-turn world: every loop's turn is a power of i, and none comes nearer than one half to
the eighth turn. -/
theorem no_power_of_i_comes_near_the_eighth_turn (n : ℕ) :
    (1 / 4 : ℝ) < ‖I ^ n - exp ((Real.pi / 4 : ℝ) * I)‖ ^ 2 := by
  have he : exp ((Real.pi / 4 : ℝ) * I) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hI : I ^ n = I ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hI, he, Complex.sq_norm]
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 4) <;> simp [Complex.normSq_apply, pow_succ] <;> nlinarith

theorem norm_three_add_four_i : ‖(3 + 4 * I : ℂ)‖ = 5 := by
  have h : ‖(3 + 4 * I : ℂ)‖ ^ 2 = 5 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  have h0 : 0 ≤ ‖(3 + 4 * I : ℂ)‖ := norm_nonneg _
  nlinarith

theorem norm_three_sub_four_i : ‖(3 - 4 * I : ℂ)‖ = 5 := by
  have h : ‖(3 - 4 * I : ℂ)‖ ^ 2 = 5 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  have h0 : 0 ≤ ‖(3 - 4 * I : ℂ)‖ := norm_nonneg _
  nlinarith

/-- At level m every product of m three-four-five turns, either way, has size five to the m. -/
theorem at_level_m_every_product_of_m_three_four_five_turns_either_way_has_size_five_to_the_m (m k : ℕ)
    (hk : k ≤ m) : ‖(3 + 4 * I : ℂ) ^ k * (3 - 4 * I) ^ (m - k)‖ = 5 ^ m := by
  rw [norm_mul, norm_pow, norm_pow, norm_three_add_four_i, norm_three_sub_four_i, ← pow_add, Nat.add_sub_cancel' hk]

theorem z_inv : z⁻¹ = (3 - 4 * I) / 5 := by
  have hz : z * ((3 - 4 * I) / 5) = 1 := by
    rw [z]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  exact inv_eq_of_mul_eq_one_right hz

/-- So as the level grows, whole-number turns of the level's size come near every turn: at some level, m turns
of three-four-five one way, over five to the m, come nearer any turn than any fineness. -/
theorem at_some_level_m_whole_number_turns_of_size_five_to_the_m_come_near_every_turn (phi eps : ℝ)
    (he : 0 < eps) :
    ∃ (m : ℕ) (g : ℂ), (g = (3 + 4 * I) ^ m ∨ g = (3 - 4 * I) ^ m) ∧ ‖g‖ = 5 ^ m ∧
      ‖g / 5 ^ m - exp (phi * I)‖ < eps := by
  obtain ⟨n, hn⟩ :=
    the_counts_of_the_three_four_five_turn_are_on_the_circle_and_come_near_every_point_at_any_fineness.2 phi eps he
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · refine ⟨k, (3 + 4 * I) ^ k, Or.inl rfl, by rw [norm_pow, norm_three_add_four_i], ?_⟩
    rwa [← div_pow, show (3 + 4 * I : ℂ) / 5 = z from rfl, ← zpow_natCast]
  · refine ⟨k, (3 - 4 * I) ^ k, Or.inr rfl, by rw [norm_pow, norm_three_sub_four_i], ?_⟩
    rwa [← div_pow, ← z_inv, inv_pow, ← zpow_natCast, ← zpow_neg]

end APFSib.Circle
