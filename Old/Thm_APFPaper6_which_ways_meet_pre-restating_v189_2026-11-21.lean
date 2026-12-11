/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_which_ways_meet
title: For the choice of which ways meet: ways that end with one heading hold numbers on one line, and ways that end with different headings hold numbers on different lines and can go on to different places; and the weight under the other choice
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_NumbersAtAHeading; Def_APFPaper6_PairsOfWays and Def_APFPaper6_PairsOfWays3 (pass
 63); Def_APFPaper6_TurnRule3Headings (pass 62). The author's "tee up the choice" of 2026-11-19 09:12 HST.
 TEE_UP_which_ways_meet_2026-11-19 sets the two answers out.
consumes_inputs: none.
statement: (heading_total_of_a_place_reading) the total read at the end's place and heading, for a
 reading of the place alone, is the total of pass 63. (the_number_at_a_heading_lies_on_one_line) with two
 directions, the total of the numbers of the ways that end with heading e, from any place and any starting
 heading s, lies on the line that is as many eighth turns from the first line as there are quarter turns
 from s to e. (a_number_on_two_lines_is_nothing) the four lines have only nothing in common.
 (the_pair_number_lies_on_the_line_of_the_turn_between) the mirror of a number on line j times a number on
 line k lies on the line of k less j. (two_numbers_on_one_line_have_a_plain_pair_number) so for two
 numbers on one line it has no second part: a whole number with a sign.
 (headings_are_told_apart_by_what_comes_next) with two directions, for two different headings at the
 start there is a place that a way with the first reaches at the next record and no way with the second
 does. (headings3_are_told_apart_by_what_comes_next) the same with three directions.
 (the_weight_if_headings_do_not_count) with two directions, if two ways meet at a place whatever their
 headings, the weight from one start is 5, 33 and 213 after one, two and three records; with the heading
 counted it is 5, 25 and 157 (pass 63).
reading: under the rule a way's heading shows in the number it holds and in what it can go on to do. Two
 ways with one heading hold their sizes and one sign between them. Two ways with different headings hold
 numbers a turn apart.
not_claimed: which ways meet (the author's to rule); what is counted where two ways meet (not ruled; the
 weight here is the square of the sum, this seat's reading); anything on lines or planes with three
 directions (by machine only); that this is the ledger's rule; the speed of light.
-/
import Definitions.Def_APFPaper6_NumbersAtAHeading
import Definitions.Def_APFPaper6_PairsOfWays3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem heading_total_of_a_place_reading (t : ℕ) (f : ℤ × ℤ → ℤ) (a : ℤ × ℤ) (d : Dir4) :
    turnTotalH t (fun p _ => f p) a d = turnTotalD t f a d := by
  induction t generalizing a d with
  | zero => rfl
  | succ k ih => simp only [turnTotalH, turnTotalD, ih]

theorem the_number_at_a_heading_lies_on_one_line (t : ℕ) (f : ℤ × ℤ → Dir4 → ℤ) (a : ℤ × ℤ)
    (s e : Dir4) (hf : ∀ p d, d ≠ e → f p d = 0) :
    OnLine (lineIndex s e) (turnTotalH t f a s) := by
  induction t generalizing a s with
  | zero =>
    cases s <;> cases e <;> simp [turnTotalH, OnLine, lineIndex, headingIndex, hf]
  | succ k ih =>
    have hs := ih (stepTo a (moveDir Move.straight s)) (moveDir Move.straight s)
    have hl := ih (stepTo a (moveDir Move.left s)) (moveDir Move.left s)
    have hr := ih (stepTo a (moveDir Move.right s)) (moveDir Move.right s)
    cases s <;> cases e <;>
      · simp [turnTotalH, sum3, gmul, moveNum, moveDir, OnLine, lineIndex, headingIndex] at hs hl hr ⊢
        omega

theorem a_number_on_two_lines_is_nothing (j k : ℕ) (hj : j < 4) (hk : k < 4) (hjk : j ≠ k)
    (z : ℤ × ℤ) (h1 : OnLine j z) (h2 : OnLine k z) : z = (0, 0) := by
  have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have ek : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  obtain ⟨z1, z2⟩ := z
  rcases ej with rfl | rfl | rfl | rfl <;> rcases ek with rfl | rfl | rfl | rfl <;>
    simp [OnLine] at h1 h2 hjk ⊢ <;> omega

theorem the_pair_number_lies_on_the_line_of_the_turn_between (j k : ℕ) (hj : j < 4) (hk : k < 4)
    (z w : ℤ × ℤ) (h1 : OnLine j z) (h2 : OnLine k w) :
    OnLine ((k + 4 - j) % 4) (gmul (gconj z) w) := by
  have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have ek : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  rcases ej with rfl | rfl | rfl | rfl <;> rcases ek with rfl | rfl | rfl | rfl <;>
    simp [OnLine] at h1 h2 ⊢ <;> subst h1 <;> subst h2 <;> simp [gmul, gconj]

theorem two_numbers_on_one_line_have_a_plain_pair_number (k : ℕ) (hk : k < 4) (z w : ℤ × ℤ)
    (h1 : OnLine k z) (h2 : OnLine k w) : (gmul (gconj z) w).2 = 0 := by
  have h := the_pair_number_lies_on_the_line_of_the_turn_between k k hk hk z w h1 h2
  have e : (k + 4 - k) % 4 = 0 := by omega
  rw [e] at h
  simpa [OnLine] using h

theorem headings_are_told_apart_by_what_comes_next (h g : Dir4) (hne : h ≠ g) :
    ∃ p : ℤ × ℤ,
      turnTotalD 1 (fun q => if q = p then 1 else 0) (0, 0) h ≠ (0, 0) ∧
        turnTotalD 1 (fun q => if q = p then 1 else 0) (0, 0) g = (0, 0) := by
  cases h <;> cases g <;>
    first
      | exact absurd rfl hne
      | exact ⟨(1, 0), by decide⟩
      | exact ⟨(-1, 0), by decide⟩
      | exact ⟨(0, 1), by decide⟩
      | exact ⟨(0, -1), by decide⟩

theorem the_weight_if_headings_do_not_count :
    pairTotalPlace 1 (fun _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (5, 0) ∧
      pairTotalPlace 2 (fun _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (33, 0) ∧
      pairTotalPlace 3 (fun _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (213, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

theorem headings3_are_told_apart_by_what_comes_next (h g : Heading) (hne : h ≠ g) :
    ∃ p : V3,
      turnTotal6 1 (fun q => if q = p then 1 else 0) ⟨0, 0, 0⟩ h ≠ ⟨0, 0, 0, 0⟩ ∧
        turnTotal6 1 (fun q => if q = p then 1 else 0) ⟨0, 0, 0⟩ g = ⟨0, 0, 0, 0⟩ := by
  cases h <;> cases g <;>
    first
      | exact absurd rfl hne
      | exact ⟨⟨1, 0, 0⟩, by decide⟩
      | exact ⟨⟨-1, 0, 0⟩, by decide⟩
      | exact ⟨⟨0, 1, 0⟩, by decide⟩
      | exact ⟨⟨0, -1, 0⟩, by decide⟩
      | exact ⟨⟨0, 0, 1⟩, by decide⟩
      | exact ⟨⟨0, 0, -1⟩, by decide⟩

end APFPaper6.TurnRule3
