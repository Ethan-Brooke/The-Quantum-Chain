/-
name: APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same
title: If what is received of two steps adds up and does not say whose step is whose, it is received of their sum, and a step of either is the same
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, two speak and one place hears, Closet 71d7c6a49, 22 December 2026, on the author's word to him of 22:07, "We need to make the full argument"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. in_the_sum_they_are_one, in_the_difference_each_denies_the_other, both_together: the two arrivals are the joint after a step of the one and after a step of the other; how their sum and their difference turn.
 2. what_cancels: the sum is nought exactly where the two deny each other, the difference exactly where they are one liar.
 3. the_sum_is_the_joint: two joints give one sum exactly when they have one fold. two_ports_tell_all: the sum and the difference fix all sixteen.
 4. it_hears_only_the_sum, a_step_of_either_is_the_same: what adds up and does not say who spoke is received of the sum alone; then a step of either is the same, a step of both the reverse, and the fold fixes it.
 5. and_back, to_be_opposite_it_must_say_who: a reading with one shared turn, taken twice, is a reading of the sum; with one counted for and the other against, it says who spoke, unless it is nought.
note: That what two hold at one place is what is received so is a premise. The raw joint keeps who spoke, and Void's second port delivers it at the same price. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho
import Theorems.Thm_APFSib_what_is_turned_over_when_both_step_is_where_the_two_are_one_liar_what_stands_still_is_where_each_denies_the_other_and_twice_a_joint_is_one_of_each
import Definitions.Def_APFSib_TwoLiarsWhoAccuseEachOther

set_option autoImplicit false

namespace APFSib.WhoSpokeIsNotSaid

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.WhereTheLiarsAre

/-- **In the sum, a step of the one and a step of the other are one and the same.** -/
theorem in_the_sum_they_are_one (R : Raw4) : added (knockFirst R) = added (knockSecond R) := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [added, knockFirst, knockSecond, knockA, knockB, add4, add1] <;> ring

/-- **In the difference, each is the reverse of the other.** The opposite rule is this port. -/
theorem in_the_difference_each_denies_the_other (R : Raw4) : differed (knockSecond R) = neg4 (differed (knockFirst R)) := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [differed, knockFirst, knockSecond, knockA, knockB, add4, add1, neg4, neg1]

/-- In the sum both together are the reverse; in the difference they are no change. -/
theorem both_together (R : Raw4) : added (both R) = neg4 (added R) ∧ differed (both R) = differed R := by
  constructor <;> (refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;>
    simp [added, differed, both, knockFirst, knockSecond, knockA, knockB, add4, add1, neg4, neg1] <;> ring)

/-- **What the sum cancels is exactly where the two deny each other, and what the difference cancels is exactly where they are one liar.** -/
theorem what_cancels (R : Raw4) :
    (added R = zero4 ↔ knockSecond R = neg4 (knockFirst R)) ∧ (differed R = zero4 ↔ knockSecond R = knockFirst R) := by
  constructor
  · constructor
    · intro h
      have h0 := congrArg Raw4.b00 h; have h1 := congrArg Raw4.b01 h
      have h2 := congrArg Raw4.b10 h; have h3 := congrArg Raw4.b11 h
      simp only [added, add4, zero4, add1, Joint.mk.injEq] at h0 h1 h2 h3
      refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp only [neg4, neg1] <;> omega
    · intro h; rw [added, h]
      refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [add4, add1, neg4, neg1, zero4]
  · constructor
    · intro h
      have h0 := congrArg Raw4.b00 h; have h1 := congrArg Raw4.b01 h
      have h2 := congrArg Raw4.b10 h; have h3 := congrArg Raw4.b11 h
      simp only [differed, add4, neg4, neg1, zero4, add1, Joint.mk.injEq] at h0 h1 h2 h3
      refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> omega
    · intro h; rw [differed, h]
      refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [add4, add1, neg4, neg1, zero4]

/-- **The sum loses who spoke and nothing else:** two joints give the same sum exactly when `pairOf`'s joint of them is the same. -/
theorem the_sum_is_the_joint (R S : Raw4) : added R = added S ↔ fold4 R = fold4 S := by
  constructor
  · intro h
    have h0 := congrArg Raw4.b00 h; have h1 := congrArg Raw4.b01 h
    have h2 := congrArg Raw4.b10 h; have h3 := congrArg Raw4.b11 h
    simp only [added, add4, knockFirst, knockSecond, knockA, knockB, add1, Joint.mk.injEq] at h0 h1 h2 h3
    simp only [fold4, fold, numOf, Prod.mk.injEq, Num4.mk.injEq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega
  · intro h
    simp only [fold4, fold, numOf, Prod.mk.injEq, Num4.mk.injEq] at h
    obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := h
    refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp only [added, add4, knockFirst, knockSecond, knockA, knockB, add1] <;> omega

/-- **The two ports together tell everything, who spoke among it.** (Void's `intact`, on all sixteen.) -/
theorem two_ports_tell_all (R S : Raw4) (s : added R = added S) (d : differed R = differed S) : R = S := by
  have h0 := congrArg Raw4.b00 s; have h1 := congrArg Raw4.b01 s
  have h2 := congrArg Raw4.b10 s; have h3 := congrArg Raw4.b11 s
  have k0 := congrArg Raw4.b00 d; have k1 := congrArg Raw4.b01 d
  have k2 := congrArg Raw4.b10 d; have k3 := congrArg Raw4.b11 d
  simp only [added, differed, add4, neg4, neg1, knockFirst, knockSecond, knockA, knockB, add1, Joint.mk.injEq] at h0 h1 h2 h3 k0 k1 k2 k3
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> omega

variable {W : Type*} [AddCommGroup W]

theorem add_zero4 (X : Raw4) : add4 X zero4 = X ∧ add4 zero4 X = X := by
  constructor <;> (refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [add4, add1, zero4])

/-- **If what is received adds up and does not say who spoke, it is received of the sum alone.** -/
theorem it_hears_only_the_sum {F : Raw4 → Raw4 → W} (a : AddsUp F) (n : DoesNotSayWho F) (X Y : Raw4) :
    F X Y = F (add4 X Y) zero4 := by
  have e := a X zero4 Y zero4
  have s := a X zero4 zero4 Y
  rw [(add_zero4 X).1, (add_zero4 Y).2] at s
  rw [(add_zero4 zero4).1] at e
  rw [s, e, n zero4 Y]

/-- **The theorem.** If what is received adds up and does not say who spoke, then a step of either is the same step of it,
the step of both is its reverse, and it is fixed by `pairOf`'s joint. -/
theorem a_step_of_either_is_the_same {F : Raw4 → Raw4 → W} (a : AddsUp F) (n : DoesNotSayWho F) :
    let J := fun R => F (knockFirst R) (knockSecond R)
    (∀ R, J (knockFirst R) = J (knockSecond R)) ∧ (∀ R, J (both R) = -J R) ∧ (∀ R S, fold4 R = fold4 S → J R = J S) := by
  intro J
  have j : ∀ R, J R = F (added R) zero4 := fun R => it_hears_only_the_sum a n _ _
  refine ⟨fun R => ?_, fun R => ?_, fun R S h => ?_⟩
  · rw [j, j, in_the_sum_they_are_one]
  · rw [j, j, (both_together R).1]
    have z : F zero4 zero4 = 0 := by
      have t := a zero4 zero4 zero4 zero4
      rw [(add_zero4 zero4).1] at t; exact left_eq_add.mp t
    have t := a (added R) zero4 (neg4 (added R)) zero4
    have c : add4 (added R) (neg4 (added R)) = zero4 := by
      refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [add4, add1, neg4, neg1, zero4]
    rw [c, (add_zero4 zero4).1, z] at t
    exact (neg_eq_of_add_eq_zero_right t.symm).symm
  · rw [j, j, (the_sum_is_the_joint R S).mpr h]

/-- **It is no stronger than the shared turn either:** a reading of the joint with one shared turn, taken twice, is a reading of the sum. -/
theorem and_back {J : Raw4 → W} (a : Adds J) (t : ∀ R, J (knockFirst R) = J (knockSecond R)) (R : Raw4) :
    J (added R) = J (knockFirst R) + J (knockFirst R) := by rw [added, a, ← t]

theorem to_be_opposite_it_must_say_who {J : Raw4 → W} (a : Adds J) (double : ∀ w : W, w + w = 0 → w = 0) :
    AddsUp (forAndAgainst J) ∧ (DoesNotSayWho (forAndAgainst J) → ∀ X, J X = 0) := by
  have z : J zero4 = 0 := by
    have t := a zero4 zero4; rw [(add_zero4 zero4).1] at t; exact left_eq_add.mp t
  refine ⟨fun X Y X' Y' => by simp only [forAndAgainst]; rw [a X X', a Y Y']; abel, fun h X => ?_⟩
  have t := h X zero4
  simp only [forAndAgainst, z, sub_zero, zero_sub] at t
  exact double _ (by nth_rewrite 1 [t]; exact neg_add_cancel _)

end APFSib.WhoSpokeIsNotSaid
