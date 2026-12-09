/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_the_builders_joining_of_19_November_is_a_two_part_number_of_a_joiner_that_done_twice_is_the_reverse_on_the_eight_lines_it_comes_back_in_four_and_the_gate_never_comes_back
title: The builder's joining of a wave to its partner, of 19 November, is a whole-number mix of doing nothing
 and one joiner that done twice is the reverse. One joining after another is the joining of their two-part
 product. A two-part number on the eight lines, taken four times, is a whole multiple of doing nothing. The
 gate (2, 1), taken any number of times, never is
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 07:28 Pacific: "Proceed, but let's focus on a derivation vs the
 ruling." A direction, NOT a ruling. The builder's Def_APFPaper6_JoinedHands (joinPair), Def_APFPaper6_LongWaves3
 (nadd, nscale), Def_APFPaper6_TurnRule3 (Num4, qmul) and Def_APFPaper6_TurnRule (gmul), imported and not changed.
status: SUPPLIED definitions under statements 1 to 4 (the builder's four-part number and his joining, which his
 own records call supplied). Statements 5 to 8 are arithmetic of whole two-part numbers and use nothing else.
 NOT typed here: that a two-part number off the eight lines never comes back. It is typed for the gate (2, 1)
 only. ON FILE BEFORE THIS: the builder typed on 2026-11-20 that the step with number (3, 4), which is (2, 1)
 taken twice, never comes back (Thm_APFPaper6_a_step_with_number_three_four_never_comes_back_and_keeps_every_share),
 and on 2026-11-19 that a full quarter turn in place reverses in two cycles and returns in four
 (Thm_APFPaper6_between_a_way_and_a_hold). Statement 6 is his fact for (2, 1) itself, and statement 2 is the
 second with no cycle.
statement: in words. (1) The turn about the last axis, done twice, is the reverse. (2) The joining with numbers
 nought and one, with no cycle, done twice, is the reverse of both the wave and its partner. (3) With no
 cycle, one joining after another is the joining whose two numbers are the two-part product of theirs. (4) With
 any cycles, the joining is the joining with no cycle done after the cycles. (5) A two-part number on the eight
 lines, taken four times by the two-part product, has second part nought. (6) The number (2, 1), taken any
 number of times from once on, never has second part nought. (7) Doing nothing and the corner, added, are the
 number (2, 1). (8) Every whole two-part number is a whole-number sum of doing nothing and the corner. (9) For a
 wave and its partner, take the turn about the last axis on both, and that turn on the wave with its reverse on
 the partner. The second, done twice, is the reverse. The two go with each other. The reverse of one after the
 other keeps the wave and reverses the partner. And the joiner of statement 2 turns the second round.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.JoiningAsATwoPartNumber

open APFPaper6.TurnRule3
open APFPaper6.TurnRule (gmul)

/-- 1. The turn about the last axis, done twice, is the reverse. -/
theorem the_turn_about_the_last_axis_done_twice_is_the_reverse (q : Num4) :
    qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ q) = nscale (-1) q := by
  ext <;> simp only [qmul, nscale] <;> ring

/-- 2. The joining with numbers nought and one, with no cycle, done twice, is the reverse of both. -/
theorem the_joining_with_numbers_nought_and_one_done_twice_is_the_reverse_of_the_wave_and_of_its_partner
    (ψ : Num4 × Num4) :
    joinPair 0 1 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (joinPair 0 1 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ)
      = (nscale (-1) ψ.1, nscale (-1) ψ.2) := by
  apply Prod.ext <;> (ext <;> simp only [joinPair, qmul, nadd, nscale] <;> ring)

/-- 3. With no cycle, one joining after another is the joining of their two-part product. -/
theorem with_no_cycle_one_joining_after_another_is_the_joining_of_their_two_part_product
    (c s c' s' : ℤ) (ψ : Num4 × Num4) :
    joinPair c' s' ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (joinPair c s ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ)
      = joinPair (gmul (c', s') (c, s)).1 (gmul (c', s') (c, s)).2 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ := by
  apply Prod.ext <;> (ext <;> simp only [joinPair, qmul, nadd, nscale, gmul] <;> ring)

/-- 4. With any cycles, the joining is the joining with no cycle done after the cycles. -/
theorem with_any_cycles_the_joining_is_the_joining_with_no_cycle_done_after_the_cycles
    (c s : ℤ) (A B : Num4) (ψ : Num4 × Num4) :
    joinPair c s A B ψ = joinPair c s ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (qmul A ψ.1, qmul B ψ.2) := by
  apply Prod.ext <;> (ext <;> simp only [joinPair, qmul, nadd, nscale] <;> ring)

/-- 5. A two-part number on the eight lines, taken four times, has second part nought. -/
theorem a_two_part_number_on_the_eight_lines_taken_four_times_has_second_part_nought (z : ℤ × ℤ)
    (h : z.1 * z.2 * (z.1 * z.1 - z.2 * z.2) = 0) :
    (gmul (gmul z z) (gmul z z)).2 = 0 := by
  simp only [gmul]
  linear_combination 4 * h

/-- 6. The gate (2, 1), taken any number of times from once on, never has second part nought. -/
theorem the_gate_two_one_taken_any_number_of_times_never_has_second_part_nought (n : ℕ) :
    ((List.replicate (n + 1) ((2 : ℤ), (1 : ℤ))).foldr gmul (1, 0)).2 ≠ 0 := by
  have key : ∀ k : ℕ, ∃ a b : ℤ,
      (List.replicate (k + 1) ((2 : ℤ), (1 : ℤ))).foldr gmul (1, 0) = (a, b)
        ∧ ((a % 5 = 2 ∧ b % 5 = 1) ∨ (a % 5 = 3 ∧ b % 5 = 4)) := by
    intro k
    induction k with
    | zero => exact ⟨2, 1, by simp [gmul], by omega⟩
    | succ k ih =>
      obtain ⟨a, b, hab, h⟩ := ih
      refine ⟨2 * a - 1 * b, 2 * b + 1 * a, ?_, by omega⟩
      rw [List.replicate_succ, List.foldr_cons, hab]
      rfl
  obtain ⟨a, b, hab, h⟩ := key n
  rw [hab]
  show b ≠ 0
  omega

/-- 7. Doing nothing and the corner, added, are the gate (2, 1). -/
theorem doing_nothing_and_the_corner_added_are_the_number_two_one :
    (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) + ((1 : ℤ), (1 : ℤ)) = ((2 : ℤ), (1 : ℤ)) := by
  rfl

/-- 8. Every whole two-part number is a whole-number sum of doing nothing and the corner. -/
theorem every_whole_two_part_number_is_a_whole_number_sum_of_doing_nothing_and_the_corner (c s : ℤ) :
    (c - s) • (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ) + s • ((1 : ℤ), (1 : ℤ)) = (c, s) := by
  ext <;> simp

/-- 9. A wave and its partner are the two halves of a hand made by two knocks, and the builder's joiner turns
the second knock round. Written on pairs of four-part numbers, with no ring of processes set up. -/
theorem a_wave_and_its_partner_are_the_two_halves_of_a_hand_and_the_joiner_turns_the_second_knock_round
    (ψ : Num4 × Num4) :
    (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.1),
        nscale (-1) (qmul ⟨0, 0, 0, 1⟩ (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ ψ.2))))
        = (nscale (-1) ψ.1, nscale (-1) ψ.2)
      ∧ (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.1), qmul ⟨0, 0, 0, 1⟩ (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ ψ.2)))
        = (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.1), nscale (-1) (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.2)))
      ∧ (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.1)),
          nscale (-1) (qmul ⟨0, 0, 0, 1⟩ (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ ψ.2))))
        = (ψ.1, nscale (-1) ψ.2)
      ∧ (qmul ⟨0, 0, 0, 1⟩ (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ ψ.2)), qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.1))
        = (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.2)),
            nscale (-1) (nscale (-1) (qmul ⟨0, 0, 0, 1⟩ (qmul ⟨0, 0, 0, 1⟩ ψ.1)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> (ext <;> simp only [qmul, nscale] <;> ring))

end APFSib.JoiningAsATwoPartNumber
