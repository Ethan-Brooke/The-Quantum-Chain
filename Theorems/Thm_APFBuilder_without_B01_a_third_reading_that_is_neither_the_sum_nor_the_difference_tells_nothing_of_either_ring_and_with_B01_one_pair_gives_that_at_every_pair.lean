/-
name: APFBuilder_without_B01_a_third_reading_that_is_neither_the_sum_nor_the_difference_tells_nothing_of_either_ring_and_with_B01_one_pair_gives_that_at_every_pair
title: Without B01 a third reading that is neither the sum nor the difference tells nothing of either ring, and with B01 one pair gives that at every pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, a check of what each condition does in Sib's page of 08:18; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. without_B01_there_is_a_third: `crossed` adds, is held, tells nothing at any raw pair of how far either ring has been turned, and is the same with the two changed over. A turn of either is not the same change of
    it, nor the other taken back. It holds two raw joints alike that a step tells apart.
 2. one_pair_gives_every_pair, every_pair_gives_one_pair: with Sib's other three conditions, his third, asked of one raw pair, and B06's, that nothing is told of either ring at any raw pair, are the same.
note: So B01, read as "what a step does to what is held is fixed by what is held", does work in the fork that B06 and the changing over do not do alone. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AReadingOfTwoRingsThatTellsNothingOfHowFarEitherHasBeenTurned
import Theorems.Thm_APFSib_what_two_rings_hold_that_speaks_of_neither_alone_is_the_sum_or_the_difference_of_their_turns_and_any_one_of_three_statements_says_the_sum_so_it_is_pairOf
import Definitions.Def_APFSib_WhatTwoRingsHoldThatSpeaksOfNoOneMemberAlone

set_option autoImplicit false

namespace APFBuilder.WithoutB01

open APFOccupant.RankFour APFPaper6.TurnRule3 APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.WhoSpokeIsNotSaid APFSib.SpeaksOfNoOneAlone

variable {W : Type*} [AddCommGroup W]

/-- **1. The control.** The crossed reading adds, is held, tells nothing of how far either one has been turned, and is the same with
the two changed over. A turn of either is still not the same change of it, nor the other taken back. What it fails is B01: two
raw joints that it holds alike are held apart after a step. -/
theorem without_B01_there_is_a_third : (∀ x y, crossed (add1 x y) = crossed x + crossed y) ∧ crossed (neg1 one) ≠ crossed one ∧
    NothingOfEither crossed ∧ (∀ x, crossed (over x) = crossed x) ∧ ¬ Shared crossed ∧ ¬ Opposite crossed ∧
    ∃ x y, crossed x = crossed y ∧ crossed (knockA x) ≠ crossed (knockA y) := by
  refine ⟨fun x y => ?_, by decide, by unfold NothingOfEither; decide, fun x => ?_, fun s => ?_, fun o => ?_, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, by decide, by decide⟩
  · simp only [crossed, add1, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
  · simp only [crossed, over, Prod.mk.injEq]; exact ⟨trivial, add_comm _ _⟩
  · exact absurd (s ⟨0, 1, 0, 0⟩) (by decide)
  · exact absurd (o ⟨1, 0, 0, 0⟩) (by decide)

/-- **2. With B01, one pair is enough.** Sib's four conditions, asked of one raw pair, give B06's condition at every one. -/
theorem one_pair_gives_every_pair {F : Joint → W} (h : Joined F) : NothingOfEither F := by
  rcases the_fork h with s | s
  · have e : ∀ i j : Fin 4, F (turnedA i (turnedB j one)) = quarters (F one) (F (knockA one)) (i + j) := by
      intro i j
      rw [shared_reads h s]
      generalize F one = u
      generalize F (knockA one) = v
      fin_cases i <;> fin_cases j <;> simp [turnedA, turnedB, knockA, knockB, one, fold, quarters]
    refine ⟨fun i i' j => ⟨i + j - i', ?_⟩, fun i j j' => ⟨i + j - j', ?_⟩⟩
    · rw [e, e]; congr 1; revert i i' j; decide
    · rw [e, e]; congr 1; revert i j j'; decide
  · have r : ∀ x, F x = (x.a + x.d) • F one + (x.b - x.c) • F (knockA one) := fun x => by
      rw [read_of_four h.adds x, when_opposite_it_stands_still h s, s one]
      generalize F one = u
      generalize F (knockB one) = v
      module
    have e : ∀ i j : Fin 4, F (turnedA i (turnedB j one)) = quarters (F one) (F (knockA one)) (i - j) := by
      intro i j
      rw [r]
      generalize F one = u
      generalize F (knockA one) = v
      fin_cases i <;> fin_cases j <;> simp [turnedA, turnedB, knockA, knockB, one, quarters]
    refine ⟨fun i i' j => ⟨i' + j - i, ?_⟩, fun i j j' => ⟨i + j' - j, ?_⟩⟩
    · rw [e, e]; congr 1; revert i i' j; decide
    · rw [e, e]; congr 1; revert i j j'; decide

/-- **3. And one pair asks no more than that.** B06's condition at every raw pair gives the one that Sib asks of one. So, with the other
three, the two are the same condition. -/
theorem every_pair_gives_one_pair {V : Type*} {F : Joint → V} (h : NothingOfEither F) : ∃ k : ℕ, F (knockA (turnedB k one)) = F one := by
  obtain ⟨j, e⟩ := h.1 0 1 0
  exact ⟨j, e.symm⟩

end APFBuilder.WithoutB01
