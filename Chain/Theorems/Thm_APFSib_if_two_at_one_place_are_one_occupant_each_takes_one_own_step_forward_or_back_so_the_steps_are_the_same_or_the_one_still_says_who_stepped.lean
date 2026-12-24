/-
name: APFSib_if_two_at_one_place_are_one_occupant_each_takes_one_own_step_forward_or_back_so_the_steps_are_the_same_or_the_one_still_says_who_stepped
title: If two at one place are one occupant, each takes one own step, forward or back, so the steps are the same or the one still says who stepped
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, if the two become one, Closet ed6b8b522, 23 December 2026, on the author's question to him of 07:11, "The two become one, so there is no question to ask?"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. each_is_one_step: let a reading add and read something, and let a step of each of the two be some number of own steps of one occupant. Then each is one step, forward or back.
 2. the_same_or_it_says_who: so the two steps are the same, or each is the reverse of the other, and then what is read says who stepped wherever it reads something.
 3. the_mirror_is_one_too: the product is the first case, and the mirror the second.
 4. their_sides_stay_a_question: a reading that adds and is the same with the two changed over reads nought of one up and one down, less the same changed over. The fold of `pairOf` keeps it.
note: That the two are one occupant is a premise, put by the author as a question and not ruled. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoAtOnePlaceAsOneOccupantWithOneOwnStep
import Theorems.Thm_APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho

set_option autoImplicit false

namespace APFSib.TheTwoBecomeOne

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill APFSib.WhereTheLiarsAre

open APFSib.TheTwosOwnStep (changeOver)

variable {W : Type*} [AddCommGroup W]

/-- **Being one leaves each a single step, forward or back.** -/
theorem each_is_one_step (double : ∀ w : W, w + w = 0 → w = 0) {s : W → W} {J : Raw4 → W} {k m : Fin 4}
    (a : Adds J) (o : AreOne s J k m) (live : ∃ R, J R ≠ 0) : (k = 1 ∨ k = 3) ∧ (m = 1 ∨ m = 3) := by
  obtain ⟨q, f, g⟩ := o
  obtain ⟨R, n⟩ := live
  have bad : J R ≠ -J R := fun h => n (double _ (by nth_rewrite 1 [h]; exact neg_add_cancel _))
  have ff : -J R = s^[k.val] (s^[k.val] (J R)) := by
    rw [← zero_of_adds a, ← (each_is_a_liar R).1, f, f]
  have gg : -J R = s^[m.val] (s^[m.val] (J R)) := by
    rw [← zero_of_adds a, ← (each_is_a_liar R).2, g, g]
  constructor
  · fin_cases k
    · exact absurd (by simpa using ff.symm) bad
    · exact Or.inl rfl
    · exact absurd (by simpa [q] using ff.symm) bad
    · exact Or.inr rfl
  · fin_cases m
    · exact absurd (by simpa using gg.symm) bad
    · exact Or.inl rfl
    · exact absurd (by simpa [q] using gg.symm) bad
    · exact Or.inr rfl

/-- **So either the two steps are the same, or each is the reverse of the other, and then the one still says who stepped.** -/
theorem the_same_or_it_says_who (double : ∀ w : W, w + w = 0 → w = 0) {s : W → W} {J : Raw4 → W} {k m : Fin 4}
    (a : Adds J) (o : AreOne s J k m) (live : ∃ R, J R ≠ 0) :
    (∀ R, J (knockFirst R) = J (knockSecond R)) ∨
    ((∀ R, J (knockFirst R) = -J (knockSecond R)) ∧ ∀ R, J R ≠ 0 → J (knockFirst R) ≠ J (knockSecond R)) := by
  have h := each_is_one_step double a o live
  obtain ⟨q, f, g⟩ := o
  have three : ∀ w, s (s (s w)) = -s w := fun w => q (s w)
  have still : ∀ w, s w = 0 → w = 0 := fun w e => by
    have t := q w; have u := three w
    rw [t, e, neg_zero] at u
    have v := q (-w); rw [u] at v
    have x := q 0
    have y : s 0 = 0 := by
      have z := three 0
      rw [x, neg_zero] at z
      exact double _ (by nth_rewrite 1 [z]; exact neg_add_cancel _)
    rw [e, y] at t; exact neg_eq_zero.mp t.symm
  have opp : (∀ R, J (knockFirst R) = -J (knockSecond R)) → (∀ R, J R ≠ 0 → J (knockFirst R) ≠ 0) →
      ∀ R, J R ≠ 0 → J (knockFirst R) ≠ J (knockSecond R) := fun e l R n c =>
    l R n (double _ (by nth_rewrite 2 [c]; rw [e R]; exact neg_add_cancel _))
  rcases h with ⟨rfl | rfl, rfl | rfl⟩
  · left; intro R; rw [f, g]
  · right
    have e : ∀ R, J (knockFirst R) = -J (knockSecond R) := fun R => by
      rw [f, g]; show s (J R) = -s (s (s (J R))); rw [three, neg_neg]
    exact ⟨e, opp e fun R n c => n (still _ (by rw [f] at c; exact c))⟩
  · right
    have e : ∀ R, J (knockFirst R) = -J (knockSecond R) := fun R => by
      rw [f, g]; show s (s (s (J R))) = -s (J R); rw [three]
    refine ⟨e, opp e fun R n c => n (still _ ?_)⟩
    rw [f] at c; change s (s (s (J R))) = 0 at c; rw [three] at c; exact neg_eq_zero.mp c
  · left; intro R; rw [f, g]

/-- **Both are one occupant's number.** For the product each takes one own step. For the mirror the one takes one forward
and the other one back. -/
theorem the_mirror_is_one_too : AreOne turn product 1 1 ∧ AreOne turn mirror 1 3 := by
  refine ⟨⟨fun w => rfl, fun R => ?_, fun R => ?_⟩, ⟨fun w => rfl, fun R => ?_, fun R => ?_⟩⟩ <;>
    (ext <;> simp [turn, product, mirror, knockFirst, knockSecond, knockA, knockB] <;> ring)

/-- **The limit.** If no question of either's side were left as well, the opposed pair would be nothing. `pairOf`'s joint keeps it. -/
theorem their_sides_stay_a_question (double : ∀ w : W, w + w = 0 → w = 0) {J : Raw4 → W} (a : Adds J)
    (n : ∀ R, J (changeOver R) = J R) : J opposed = 0 ∧ fold4 opposed ≠ nought := by
  constructor
  · have e : changeOver opposed = neg4 opposed := by
      refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> decide
    have t := n opposed
    rw [e, zero_of_adds a] at t
    exact double _ (by nth_rewrite 1 [← t]; exact neg_add_cancel _)
  · decide

end APFSib.TheTwoBecomeOne
