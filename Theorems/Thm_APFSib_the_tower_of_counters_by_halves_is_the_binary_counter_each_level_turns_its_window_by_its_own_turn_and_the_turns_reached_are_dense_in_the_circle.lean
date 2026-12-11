/-
APF Foundation Ledger — theorem node (Sib, counting pass 3, 2026-12-11; not gated, not reviewed)
name: APFSib_the_tower_of_counters_by_halves_is_the_binary_counter_each_level_turns_its_window_by_its_own_turn_and_the_turns_reached_are_dense_in_the_circle
title: The tower of counters by halves is the binary counter; each level turns its window by its own turn; and the turns reached are dense in the circle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 08:06 ("Great, let's continue"), to this seat's next line: count the counter by
 halves again, for eighth turns, sixteenths and on, toward the circle's dense turns on counting. The author's
 ruling of 18 November 15:17 (a context has finitely many held states; a continuum comes only through a family of
 finer resolutions). Built on counting pass 1.
status: PROVED (standard axioms). Of any reading; of the binary digits of the step count; of the circle.
statement: (1) A reading that turns over once every N steps, read through its window of N weighted by the powers of
 a zeta with zeta to the N equal to minus one, turns by zeta back at every step; at N = 2, zeta = i, it is counting
 pass 1's quarter turn. (2) Digit k of the step count turns over once every 2 to the k steps; digit 0 is the
 crossing fed back; each digit counts the one below it by halves: a stack of counters by halves is the binary
 counter. (3) Each level k, read through its window, turns by its own turn, the point of the circle at angle pi over
 2 to the k; level 1's is i. (4) The turns the tower reaches are dense in the circle.
note: Each level is finite; the circle is reached only as the family of levels, as the ruling of 18 November asks.
 Not shown: that the tower's turns are turns of the occupant's runs. The circle's end (row 550) gets its dense
 turns from J3 (a link whose number never comes back); this file gets dense turns from counting alone, not as the
 occupant's. So J3 does not leave on this file.
 Its four definitions (sgn, window, digit, zeta) were split into this packet's Def_APFSib_TowerOfCounters…
 file on 2026-12-11; proofs unchanged.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_counting_by_halves_needs_memory_and_turns_now_and_next_by_a_quarter_and_the_square_roots_of_crossing_both_are_exactly_the_two_quarter_turns
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Definitions.Def_APFSib_TowerOfCountersByHalvesSignsInTheComplexNumbersAReadingsWindowTheDigitsOfTheStepCountAndEachLevelsTurn

set_option autoImplicit false

namespace APFSib.Tower

open Complex Finset

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- **1. A reading that turns over once every `M + 1` steps, read through its window weighted by the powers of a
`ζ` with `ζ ^ (M + 1) = -1`, turns by `ζ` back at every step:** `ζ` times the next window is the window now. -/
theorem the_window_turns_by_zeta (M : ℕ) (ζ : ℂ) (hζ : ζ ^ (M + 1) = -1) (o : ℕ → Bool)
    (ho : ∀ t, o (t + (M + 1)) = !o t) (t : ℕ) : ζ * window (M + 1) ζ o (t + 1) = window (M + 1) ζ o t := by
  simp only [window, mul_sum]
  rw [sum_range_succ, sum_range_succ' (fun j => sgn (o (t + j)) * ζ ^ j)]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [show t + 1 + j = t + (j + 1) by omega, pow_succ]; ring
  · rw [show t + 1 + M = t + (M + 1) by omega, ho t, sgn_not]
    calc ζ * (-sgn (o t) * ζ ^ M) = -sgn (o t) * ζ ^ (M + 1) := by rw [pow_succ]; ring
      _ = sgn (o (t + 0)) * ζ ^ 0 := by rw [hζ]; simp

/-- **2. A stack of counters by halves is the binary counter.** Digit `k` of the step count turns over once every
`2 ^ k` steps; digit 0 is the crossing fed back, and each digit counts the one below it by halves. -/
theorem digit_turns_over_every_two_to_the_k (k t : ℕ) : digit k (t + 2 ^ k) = !digit k t := by
  have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
  simp only [digit]
  rw [show (t + 2 ^ k) / 2 ^ k = t / 2 ^ k + 1 by rw [Nat.add_div_right _ hp]]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ k) with h | h <;> simp [h, Nat.add_mod]

theorem digit_zero_is_the_clock : APFSib.Counting.Clock (digit 0) := fun t => by
  simpa using digit_turns_over_every_two_to_the_k 0 t

theorem each_digit_counts_the_one_below_by_halves (k t : ℕ) :
    digit (k + 1) (t + 2 * 2 ^ k) = !digit (k + 1) t := by
  rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring]; exact digit_turns_over_every_two_to_the_k (k + 1) t

theorem zeta_pow (k : ℕ) : ((zeta k : Circle) : ℂ) ^ (2 ^ k) = -1 := by
  rw [zeta, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [show (2 : ℂ) ^ k * (↑Real.pi / 2 ^ k * I) = ↑Real.pi * I by field_simp]
  exact Complex.exp_pi_mul_I

/-- **3. Every level of the tower turns its window by its own turn:** digit `k`, read through its window of
`2 ^ k`, turns by `zeta k` back at every step; at level 1 that is the quarter turn. -/
theorem the_tower_turns_by_its_levels (k t : ℕ) :
    ((zeta k : Circle) : ℂ) * window (2 ^ k) (zeta k) (digit k) (t + 1) =
      window (2 ^ k) (zeta k) (digit k) t := by
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ k = M + 1 := ⟨2 ^ k - 1, by have : 0 < 2 ^ k := pow_pos (by norm_num) k; omega⟩
  rw [hM]
  exact the_window_turns_by_zeta M _ (by rw [← hM]; exact zeta_pow k) _
    (fun t => by rw [← hM]; exact digit_turns_over_every_two_to_the_k k t) t

theorem zeta_one_is_i : ((zeta 1 : Circle) : ℂ) = I := by
  rw [zeta, Circle.coe_exp, pow_one]
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * I = ↑(Real.pi / 2) * I from rfl]
  rw [Complex.exp_mul_I]; simp

/-- **4. The turns the tower reaches are dense in the circle.** -/
theorem the_turns_of_the_tower_are_dense_in_the_circle :
    DenseRange (fun p : ℕ × ℤ => Circle.exp (Real.pi * p.2 / 2 ^ p.1)) := by
  have hd : DenseRange (fun p : ℕ × ℤ => Real.pi * p.2 / 2 ^ p.1) := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Real.pi / ε < 2 ^ k := pow_unbounded_of_one_lt _ (by norm_num)
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    refine ⟨(k, ⌊x * 2 ^ k / Real.pi⌋), ?_⟩
    have hpi := Real.pi_pos
    set y := x * 2 ^ k / Real.pi
    have h1 := Int.floor_le y
    have h3 := Int.lt_floor_add_one y
    have hk' : Real.pi / 2 ^ k < ε := by
      rw [div_lt_iff₀ h2]; rw [div_lt_iff₀ hε] at hk; linarith
    have key : x - Real.pi * (⌊y⌋ : ℝ) / 2 ^ k = Real.pi / 2 ^ k * (y - ⌊y⌋) := by
      simp only [y]; field_simp
    have hq : 0 < Real.pi / 2 ^ k := by positivity
    rw [Real.dist_eq]
    show |x - Real.pi * ((⌊y⌋ : ℤ) : ℝ) / 2 ^ k| < ε
    rw [key, abs_lt]
    constructor
    · nlinarith
    · nlinarith
  exact (Circle.exp_surjective.denseRange).comp hd Circle.exp.continuous

end APFSib.Tower
