/-
name: APFSib_what_is_turned_over_when_both_step_is_where_the_two_are_one_liar_what_stands_still_is_where_each_denies_the_other_and_twice_a_joint_is_one_of_each
title: What is turned over when both step is where the two are one liar, what stands still is where each denies the other, and twice a joint is one of each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, where the liars are in the joint of two, Closet 1e41fa620, 22 December 2026, on the author's word to him of 22:02, "Where are the liars in this"; research, carried under record
 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. each_is_a_liar, together_they_are_no_liar: the own step of either, said twice, is the reverse; a step of both, said twice, is no change.
 2. turned_over_is_one_liar: a joint is reversed by a step of both exactly when a step of either is the same.
 3. standing_still_is_two_who_deny: it is as it was exactly when a step of the one is the reverse of a step of the other.
 4. every_joint_is_one_of_each: any joint, taken twice, is one of each kind side by side.
 5. two_who_accuse_each_other: one up and one down, with the same changed over, is unchanged when the two are changed over, and no two separate numbers have its fold.
note: Plain algebra of the two knocks on the raw joint. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoLiarsWhoAccuseEachOther
import Theorems.Thm_APFSib_a_step_of_two_that_does_not_say_which_is_which_and_along_which_what_they_hold_is_held_is_one_step_of_each_and_then_a_turn_of_either_is_the_same
import Definitions.Def_APFSib_TheSixteenStepsOfTwoAndAStepThatDoesNotSayWhichIsWhich

set_option autoImplicit false

namespace APFSib.WhereTheLiarsAre

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.TheTwosOwnStep

/-- **Each is a liar.** Its own step, said twice, is the reverse. -/
theorem each_is_a_liar (R : Raw4) : knockFirst (knockFirst R) = neg4 R ∧ knockSecond (knockSecond R) = neg4 R := by
  constructor <;> (refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [knockFirst, knockSecond, knockA, knockB, neg4, neg1])

/-- **The two together are no liar.** Both step, said twice, is no change. -/
theorem together_they_are_no_liar (R : Raw4) : both (both R) = R := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [both, knockFirst, knockSecond, knockA, knockB]

theorem neg_neg4 (R : Raw4) : neg4 (neg4 R) = R := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [neg4, neg1]

theorem knock_neg (R : Raw4) : knockFirst (neg4 R) = neg4 (knockFirst R) := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [knockFirst, knockA, neg4, neg1]

/-- **What is turned over is where the two are one liar.** -/
theorem turned_over_is_one_liar (R : Raw4) : both R = neg4 R ↔ knockSecond R = knockFirst R := by
  constructor
  · intro h
    have t := congrArg knockFirst h
    rw [both, (each_is_a_liar _).1, knock_neg] at t
    have := congrArg neg4 t
    rwa [neg_neg4, neg_neg4] at this
  · intro h; rw [both, h, (each_is_a_liar _).1]

/-- **What stands still is where each denies the other.** -/
theorem standing_still_is_two_who_deny (R : Raw4) : both R = R ↔ knockSecond R = neg4 (knockFirst R) := by
  constructor
  · intro h
    have t := congrArg knockFirst h
    rw [both, (each_is_a_liar _).1] at t
    have := congrArg neg4 t
    rwa [neg_neg4] at this
  · intro h; rw [both, h, knock_neg, (each_is_a_liar _).1, neg_neg4]

/-- **Every joint, taken twice, is one of each kind.** -/
theorem every_joint_is_one_of_each (R : Raw4) :
    add4 R R = add4 (add4 R (neg4 (both R))) (add4 R (both R)) ∧
    knockSecond (add4 R (neg4 (both R))) = knockFirst (add4 R (neg4 (both R))) ∧
    knockSecond (add4 R (both R)) = neg4 (knockFirst (add4 R (both R))) := by
  refine ⟨?_, ?_, ?_⟩ <;> (refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;>
    simp [both, knockFirst, knockSecond, knockA, knockB, neg4, neg1, add4, add1] <;> ring)

/-- **They differ, it does not say which is which, and no two separate numbers hold it.** -/
theorem two_who_accuse_each_other :
    changeOver accusing = accusing ∧ fold4 accusing = (⟨0,0,1,0⟩, ⟨1,0,0,0⟩) ∧ ¬ ∃ x y : Num4, pairOf x y = fold4 accusing := by
  have f : fold4 accusing = (⟨0,0,1,0⟩, ⟨1,0,0,0⟩) := by decide
  refine ⟨by refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> decide, f, ?_⟩
  rintro ⟨x, y, h⟩
  rw [f] at h
  have d : (⟨x.r, x.x⟩ : GaussianInt) * ⟨y.r, y.x⟩ = 0 ∧ (⟨x.r, x.x⟩ : GaussianInt) * ⟨y.y, y.z⟩ = 1 ∧
      (⟨x.y, x.z⟩ : GaussianInt) * ⟨y.r, y.x⟩ = 1 ∧ (⟨x.y, x.z⟩ : GaussianInt) * ⟨y.y, y.z⟩ = 0 := by
    simp only [pairOf, cmul, Prod.mk.injEq, Num4.mk.injEq] at h
    obtain ⟨⟨a, b, c, e⟩, ⟨a', b', c', e'⟩⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> linarith
  obtain ⟨d0, d1, d2, d3⟩ := d
  have : (1 : GaussianInt) = 0 := by
    calc (1 : GaussianInt) = (⟨x.r, x.x⟩ * ⟨y.y, y.z⟩) * (⟨x.y, x.z⟩ * ⟨y.r, y.x⟩) := by rw [d1, d2, one_mul]
      _ = (⟨x.r, x.x⟩ * ⟨y.r, y.x⟩) * (⟨x.y, x.z⟩ * ⟨y.y, y.z⟩) := by ring
      _ = 0 := by rw [d0, zero_mul]
  exact one_ne_zero this

end APFSib.WhereTheLiarsAre
