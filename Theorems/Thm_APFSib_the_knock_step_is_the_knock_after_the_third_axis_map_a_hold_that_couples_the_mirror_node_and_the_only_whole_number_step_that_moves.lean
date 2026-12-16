/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_knock_step_is_the_knock_after_the_third_axis_map_a_hold_that_couples_the_mirror_node_and_the_only_whole_number_step_that_moves
title: The knock step is the knock after the third axis's map: a hold that couples the mirror node, and the only
 whole-number step that moves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 08:48 Pacific: "yes", to "Shall I test whether a period-4 hold pattern on
 a single field joins the two hands of the walk's own nodes and gives a Dirac mass?". Used: a way's number
 (Num4), the common knock (APFSib.Links.iTurn), and pass 754's three maps of the round, sigZ, sigYn and sigX, the
 moves weighed by their side along the first, second and third axis.
status: RESEARCH, record 196. Not of record.
statement: in words. The knock step is the knock after the third axis's map: on a way's number, i times the
 exchange of its two parts.
 1. It is the number (-z, y, -x, r) from (r, x, y, z); the knock and the third map commute.
 2. It is a hold: done twice it is minus nothing done, with either sign in front.
 3. It commutes with the third axis's map and anticommutes with the first and second axes' maps: the coupling the
    mirror node needs (Sib 510, statement 2, there typed on matrices; here on the grid's whole numbers).
 4. It keeps weight.
 5. Of the steps c + i s (the exchange), with c and s whole numbers and c^2 + s^2 = 1, the only ones that move
    anything are the knock step and its negative; the others are nothing done and its negative.
note: What it means. Sib 510 typed that, at every place, the step cos mu + i sin mu b gZ with b the sign by the
 count (+ + - - in n mod 4) gaps the walk's two nodes, sin^2 E = sin^2 mu / 2. By 5, at whole numbers that step is
 the knock step, mu a quarter turn. By script (knock_step_at_a_share.py, in this packet), the step at one place in
 L cubed (L odd), with the sign by the count at each holding place, gives one field a light band whose rest turn
 per round tends to the square root of two times tan(mu/2) times the share: the knock step gives the square root
 of two times the share, with speed tending to one; with no sign by the count it gives no gap. Those are numbers,
 not typed. WHAT IT DOES NOT SHOW. That the knock step is a word of the world; the sign by the count from the
 tree; anything about holds at a share of places. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_a_round_of_ticks_is_a_walk_on_the_eight_body_diagonals_the_relay_three_times_is_an_eighth_turn_two_rounds_are_the_knock_and_three_anticommuting_maps_multiply_to_the_knock
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFOne.RoundWalk APFSib.Links

namespace APFSib.KnockStep

/-- 1. **The knock step** on a way's number: i times the exchange of its two parts. -/
theorem the_knock_after_the_third_map_is_i_times_the_exchange_of_the_parts (q : Num4) :
    iTurn (sigX q) = ⟨-q.z, q.y, -q.x, q.r⟩ := by
  rw [the_common_knock]
  simp [sigX]

/-- 1. The knock and the third axis's map commute. -/
theorem the_knock_and_the_third_map_commute (q : Num4) : iTurn (sigX q) = sigX (iTurn q) := by
  rw [the_common_knock, the_common_knock]
  simp [sigX]

/-- 2. **It is a hold:** done twice it is minus nothing done. -/
theorem the_knock_step_done_twice_is_minus_nothing_done (q : Num4) :
    iTurn (sigX (iTurn (sigX q))) = scaleN (-1) q := by
  rw [the_common_knock, the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp [sigX, scaleN]

/-- 2. With either sign in front, the same. -/
theorem the_knock_step_with_a_sign_done_twice_is_minus_nothing_done (b : ℤ) (hb : b * b = 1) (q : Num4) :
    scaleN b (iTurn (sigX (scaleN b (iTurn (sigX q))))) = scaleN (-1) q := by
  rw [the_common_knock, the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp only [sigX, scaleN, Num4.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : b * -(b * r) = -(b * b) * r := by ring
    rw [e, hb]
  · have e : b * (b * -x) = -(b * b) * x := by ring
    rw [e, hb]
  · have e : b * -(b * y) = -(b * b) * y := by ring
    rw [e, hb]
  · have e : b * (b * -z) = -(b * b) * z := by ring
    rw [e, hb]

/-- 3. **The coupling the mirror node needs.** The knock step commutes with the third axis's map. -/
theorem the_knock_step_commutes_with_the_third_map (q : Num4) :
    iTurn (sigX (sigX q)) = sigX (iTurn (sigX q)) := by
  rw [the_common_knock, the_common_knock]
  simp [sigX]

/-- 3. It anticommutes with the first axis's map. -/
theorem the_knock_step_anticommutes_with_the_first_map (q : Num4) :
    iTurn (sigX (sigZ q)) = scaleN (-1) (sigZ (iTurn (sigX q))) := by
  rw [the_common_knock, the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp only [sigX, sigZ, scaleN, Num4.mk.injEq]
  omega

/-- 3. It anticommutes with the second axis's map. -/
theorem the_knock_step_anticommutes_with_the_second_map (q : Num4) :
    iTurn (sigX (sigYn q)) = scaleN (-1) (sigYn (iTurn (sigX q))) := by
  rw [the_common_knock, the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp only [sigX, sigYn, scaleN, Num4.mk.injEq]
  omega

/-- 4. It keeps weight. -/
theorem the_knock_step_keeps_weight (q : Num4) : weight (iTurn (sigX q)) = weight q := by
  rw [the_common_knock]
  obtain ⟨r, x, y, z⟩ := q
  simp only [sigX, weight]
  ring

/-- 5. **The only whole-number steps that move.** Whole c and s with c² + s² = 1 are (±1, 0) or (0, ±1). -/
theorem whole_numbers_whose_squares_sum_to_one_are_a_unit_and_nought (c s : ℤ) (h : c * c + s * s = 1) :
    (c = 1 ∧ s = 0) ∨ (c = -1 ∧ s = 0) ∨ (c = 0 ∧ s = 1) ∨ (c = 0 ∧ s = -1) := by
  have hc : c * c ≤ 1 := by nlinarith [mul_self_nonneg s]
  have hs : s * s ≤ 1 := by nlinarith [mul_self_nonneg c]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith
  have hs1 : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hc0, hc2⟩ := hc1
  obtain ⟨hs0, hs2⟩ := hs1
  interval_cases c <;> interval_cases s <;> simp_all

/-- 5. So the step c + i s (the exchange), with such c and s, is nothing done, its negative, the knock step or
its negative. -/
theorem a_whole_number_step_is_nothing_done_or_the_knock_step_up_to_sign (c s : ℤ) (h : c * c + s * s = 1)
    (q : Num4) :
    (⟨c * q.r - s * q.z, c * q.x + s * q.y, c * q.y - s * q.x, c * q.z + s * q.r⟩ : Num4) = q ∨
    (⟨c * q.r - s * q.z, c * q.x + s * q.y, c * q.y - s * q.x, c * q.z + s * q.r⟩ : Num4) = scaleN (-1) q ∨
    (⟨c * q.r - s * q.z, c * q.x + s * q.y, c * q.y - s * q.x, c * q.z + s * q.r⟩ : Num4) = iTurn (sigX q) ∨
    (⟨c * q.r - s * q.z, c * q.x + s * q.y, c * q.y - s * q.x, c * q.z + s * q.r⟩ : Num4) =
      scaleN (-1) (iTurn (sigX q)) := by
  rw [the_knock_after_the_third_map_is_i_times_the_exchange_of_the_parts]
  rcases whole_numbers_whose_squares_sum_to_one_are_a_unit_and_nought c s h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; obtain ⟨r, x, y, z⟩ := q; simp
  · right; left; obtain ⟨r, x, y, z⟩ := q; simp [scaleN]
  · right; right; left; obtain ⟨r, x, y, z⟩ := q; simp
  · right; right; right; obtain ⟨r, x, y, z⟩ := q; simp [scaleN]

end APFSib.KnockStep
