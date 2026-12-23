/-
name: APFSib_where_nothing_told_of_two_arrivals_says_which_is_whose_and_the_two_are_added_what_is_held_is_pairOfs_joint_and_where_one_mark_says_it_all_sixteen_stay
title: Where nothing told of two arrivals says which is whose and the two are added, what is held is pairOf's joint, and where one mark says it all sixteen stay
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one context, Closet 06955c303, 23 December 2026, on the author's word to him of 07:47, "yes - but i want p10 derived"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 From each of the two comes the raw joint as its own step leaves it, with what the sender's kept marks tell.
 1. at_one_place_a_step_of_either_is_the_same: if the marks of the two tell the same, a step of the one and a step of the other leave one and the same family of arrivals, so no reading tells which it was.
 2. at_one_place_it_is_the_joint, P10_from_what_a_place_is: if arrivals of one kind are also added, two raw joints are held alike exactly when `pairOf`'s joint of them is the same, sums of pairs are held as
    sums, and a turn of either is the joint's one quarter turn.
 3. with_two_addresses_who_stepped_can_be_read, at_two_addresses_it_is_the_raw_joint: if a kept mark tells the two apart, who stepped can be read, and what is held is the whole raw joint.
note: That the marks of two at one place tell the same, that both arrive so, and that they are added are premises. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFamilyOfTwoArrivalsWithWhatTheSendersMarksTellAndItsTally
import Theorems.Thm_APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho

set_option autoImplicit false

namespace APFSib.NothingTellsThemApart

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill

open APFSib.WhereTheLiarsAre APFSib.WhoSpokeIsNotSaid

variable {Occupant Point : Type*}

theorem either_order (R : Raw4) : knockSecond (knockFirst R) = knockFirst (knockSecond R) := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [knockFirst, knockSecond, knockA, knockB]

/-- **At one place, the one's step and the other's step leave one and the same family of arrivals.** Nothing is asked of
who reads it, or how. -/
theorem at_one_place_a_step_of_either_is_the_same (tells : Occupant → Point) (a b : Occupant) (one_place : tells a = tells b)
    (R : Raw4) : arrivals tells a b (knockFirst R) = arrivals tells a b (knockSecond R) := by
  unfold arrivals
  rw [one_place, (each_is_a_liar R).1, (each_is_a_liar R).2, either_order]
  exact Multiset.pair_comm _ _

/-- So no reading whatever tells them apart. -/
theorem no_reading_tells_who_stepped {W : Type*} (tells : Occupant → Point) (a b : Occupant) (one_place : tells a = tells b)
    (read : Multiset (Point × Raw4) → W) (R : Raw4) :
    read (arrivals tells a b (knockFirst R)) = read (arrivals tells a b (knockSecond R)) :=
  congrArg read (at_one_place_a_step_of_either_is_the_same tells a b one_place R)

/-- **The step of both is the reverse,** arrival by arrival. -/
theorem at_one_place_both_are_the_reverse (tells : Occupant → Point) (a b : Occupant) (one_place : tells a = tells b)
    (R : Raw4) : arrivals tells a b (both R) = (arrivals tells a b R).map fun x => (x.1, neg4 x.2) := by
  have k2 : knockSecond (neg4 R) = neg4 (knockSecond R) := by
    refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [knockSecond, knockB, neg4, neg1]
  have e1 : knockFirst (both R) = neg4 (knockSecond R) := by rw [both, (each_is_a_liar _).1]
  have e2 : knockSecond (both R) = neg4 (knockFirst R) := by
    rw [both, either_order, (each_is_a_liar _).2, knock_neg]
  unfold arrivals
  rw [e1, e2, one_place]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  exact Multiset.pair_comm _ _

/-- **The control: two addresses.** If a kept mark tells the two apart, then who stepped can be read, on every joint but
those where the two are one liar. This is Void's second port. -/
theorem with_two_addresses_who_stepped_can_be_read (tells : Occupant → Point) (a b : Occupant) (two : tells a ≠ tells b)
    (R : Raw4) : arrivals tells a b (knockFirst R) = arrivals tells a b (knockSecond R) ↔ knockSecond R = knockFirst R := by
  rw [← turned_over_is_one_liar]
  unfold arrivals
  rw [(each_is_a_liar R).1, (each_is_a_liar R).2, either_order]
  constructor
  · intro h
    have m : (tells a, neg4 R) ∈ ({(tells a, knockFirst (knockSecond R)), (tells b, neg4 R)} : Multiset (Point × Raw4)) := by
      rw [← h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq] at m
    rcases m with m | m
    · exact m.2.symm
    · exact absurd m.1 two
  · intro h
    have : knockFirst (knockSecond R) = neg4 R := h
    rw [this]

variable [DecidableEq Point]

theorem at_one_place_they_add (tells : Occupant → Point) (a b : Occupant) (one_place : tells a = tells b) (R : Raw4) :
    tally tells a b R (tells a) = added R := by
  simp [tally, one_place, added]

/-- **At one place what is held is `pairOf`'s joint: no less and no more.** -/
theorem at_one_place_it_is_the_joint (tells : Occupant → Point) (a b : Occupant) (one_place : tells a = tells b) (R S : Raw4) :
    tally tells a b R = tally tells a b S ↔ fold4 R = fold4 S := by
  rw [← the_sum_is_the_joint]
  constructor
  · intro h
    have := congrFun h (tells a)
    rwa [at_one_place_they_add tells a b one_place, at_one_place_they_add tells a b one_place] at this
  · intro h
    funext p
    by_cases c : tells a = p
    · subst c; rw [at_one_place_they_add tells a b one_place, at_one_place_they_add tells a b one_place, h]
    · have d : tells b ≠ p := fun e => c (one_place.trans e)
      simp [tally, c, d]

theorem knock_first_back (R S : Raw4) (h : knockFirst R = knockFirst S) : R = S := by
  have k := congrArg knockFirst h
  rw [(each_is_a_liar R).1, (each_is_a_liar S).1] at k
  have := congrArg neg4 k; rwa [neg_neg4, neg_neg4] at this

/-- **At two, nothing adds, and what is held is the whole raw joint.** -/
theorem at_two_addresses_it_is_the_raw_joint (tells : Occupant → Point) (a b : Occupant) (two : tells a ≠ tells b) (R S : Raw4) :
    tally tells a b R = tally tells a b S ↔ R = S := by
  constructor
  · intro h
    have k := congrFun h (tells a)
    simp only [tally, if_true, if_neg (Ne.symm two), (add_zero4 _).1] at k
    exact knock_first_back R S k
  · rintro rfl; rfl

theorem added_adds (R S : Raw4) : added (add4 R S) = add4 (added R) (added S) := by
  refine Raw4.ext ?_ ?_ ?_ ?_ <;> ext <;> simp [added, knockFirst, knockSecond, knockA, knockB, add4, add1] <;> ring

/-- **P10, both sentences.** Two at one place, and what they hold there read by oriented multiplicity.
1. Pairs of their two numbers: a pair is held alike exactly when `pairOf` of the two numbers is.
2. Sums of such pairs: what is held of a sum is the sum.
3. And nothing more: two joints are held alike exactly when `pairOf`'s joint of them is the same.
4. A turn of either is one and the same turn of what they hold, and it is the joint's one quarter turn.
5. A turn of both is the reverse. -/
theorem P10_from_what_a_place_is (tells : Occupant → Point) (a b : Occupant) (one_place : tells a = tells b) :
    let held := fun R => tally tells a b R (tells a)
    (∀ x y x' y' : Num4, held (raw4 x y) = held (raw4 x' y') ↔ pairOf x y = pairOf x' y') ∧
    (∀ R S, held (add4 R S) = add4 (held R) (held S)) ∧
    (∀ R S, held R = held S ↔ fold4 R = fold4 S) ∧
    (∀ R, held (knockFirst R) = held (knockSecond R) ∧ fold4 (knockFirst R) = jquarter (fold4 R) ∧
      fold4 (knockSecond R) = jquarter (fold4 R)) ∧
    (∀ R, held (both R) = neg4 (held R)) := by
  intro held
  have e : ∀ R, held R = added R := at_one_place_they_add tells a b one_place
  refine ⟨fun x y x' y' => ?_, fun R S => ?_, fun R S => ?_, fun R => ⟨?_, ?_, ?_⟩, fun R => ?_⟩
  · rw [e, e, the_sum_is_the_joint, the_fold_of_the_raw_pair_is_the_paper_6_pair, the_fold_of_the_raw_pair_is_the_paper_6_pair]
  · rw [e, e, e, added_adds]
  · rw [e, e, the_sum_is_the_joint]
  · rw [e, e, in_the_sum_they_are_one R]
  · exact (both_ways_knocks_fold_to_the_joints_quarter_turn R).1
  · exact (both_ways_knocks_fold_to_the_joints_quarter_turn R).2
  · rw [e, e, (both_together R).1]

end APFSib.NothingTellsThemApart
