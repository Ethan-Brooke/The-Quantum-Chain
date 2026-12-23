/-
name: APFBuilder_B06s_clause_shuts_out_the_difference_exactly_when_some_member_of_the_group_is_left_as_it_was_by_every_common_turn_of_two_and_B02_does_not_say_which_group
title: B06's clause shuts out the difference exactly when some member of the group is left as it was by every common turn of two, and B02 does not say which group
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the Auditor's answer that B06's clause does not by itself cover who stepped; the author, 11:05, "msgs"; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 One ring each, and a step of the one or of the other, told before it and after by the difference or by the sum.
 1. it_shuts_out_the_difference_iff: "every member has no side" fails of the difference exactly when some member is, at some step, left as it was by every common turn of the two starts.
 2. it_shuts_out_the_sum_iff: and of the sum exactly when some member is left so by every turn of the one with the other turned back, whoever steps.
 3. B02_does_not_choose: two groups of five yes or no's, each complete and each with every combination of sides held by exactly one step. The sum passes with both, and the difference with the first only.
 4. of_the_two_it_is_the_sum: for any number of rings, let what two hold be joint. It is the sum exactly when all that the one has done, its start and whether it stepped, is open.
note: So the question the Auditor leaves is which yes or no's are the members. That the clause is said of the one and of the other as wholes, and not of each yes or no, is a reading, and is as strong as the sum. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AStepOfOneOfTwoRingsAndTheYesOrNosThatCouldBeTheMembersOfTheGroup
import Theorems.Thm_APFBuilder_if_who_stepped_has_no_side_given_what_two_held_before_and_hold_after_then_what_they_hold_is_the_sum_and_the_difference_gives_it_a_side
import Definitions.Def_APFBuilder_AStepOfOneOfTwoWithWhatTheyHeldBeforeItAndHoldAfter

set_option autoImplicit false

namespace APFBuilder.WhichGroup

open APFSib.TheForkOnAnyRings APFBuilder.TheRingTheyHold APFBuilder.ThePassAndTheBill APFBuilder.WhoSteppedHasNoSide APFPaper1.RecordOccupant

theorem same_difference (s y : Move) : byDifference y = byDifference s ↔ ∃ t, y = (s.1 + t, s.2.1 + t, s.2.2) := by
  obtain ⟨a, b, w⟩ := s
  obtain ⟨c, d, v⟩ := y
  constructor
  · intro h
    have h1 : c - d = a - b := congrArg Prod.fst h
    have h2 : c + (if v then 1 else 0) - (d + if v then 0 else 1) = a + (if w then 1 else 0) - (b + if w then 0 else 1) := congrArg Prod.snd h
    have e : v = w := by
      cases v <;> cases w
      · rfl
      · exfalso
        have : (-1 : ZMod 4) = 1 := by simp at h2; linear_combination h2 - h1
        revert this; decide
      · exfalso
        have : (1 : ZMod 4) = -1 := by simp at h2; linear_combination h2 - h1
        revert this; decide
      · rfl
    subst e
    exact ⟨c - a, Prod.ext (by show c = a + (c - a); ring) (Prod.ext (by show d = b + (c - a); linear_combination -h1) rfl)⟩
  · rintro ⟨t, h⟩
    rw [h]
    refine Prod.ext ?_ ?_
    · show a + t - (b + t) = a - b; ring
    · show a + t + _ - (b + t + _) = a + _ - (b + _); ring

theorem same_sum (s y : Move) : bySum y = bySum s ↔ ∃ t v, y = (s.1 + t, s.2.1 - t, v) := by
  obtain ⟨a, b, w⟩ := s
  obtain ⟨c, d, v⟩ := y
  constructor
  · intro h
    have h1 : c + d = a + b := congrArg Prod.fst h
    exact ⟨c - a, v, Prod.ext (by show c = a + (c - a); ring) (Prod.ext (by show d = b - (c - a); linear_combination h1) rfl)⟩
  · rintro ⟨t, u, h⟩
    rw [h]
    have k : ∀ u : Bool, (if u then (1 : ZMod 4) else 0) + (if u then 0 else 1) = 1 := by decide
    refine Prod.ext ?_ ?_
    · show a + t + (b - t) = a + b; ring
    · show a + t + _ + (b - t + _) = a + _ + (b + _); linear_combination k u - k w

/-- A yes or no has no side, given what is told, exactly when something told alike reads it the other way. -/
theorem no_side_iff {D T : Type*} (reads : D → Move → Bool) (tells : Move → T) (d : D) (s : Move) :
    NoSide reads (fun w y => tells y = w) {tells s} d ↔ ∃ y, tells y = tells s ∧ reads d y ≠ reads d s := by
  constructor
  · rintro ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩
    cases h : reads d s
    · exact ⟨x, hx _ (Finset.mem_singleton_self _), by rw [ex]; decide⟩
    · exact ⟨y, hy _ (Finset.mem_singleton_self _), by rw [ey]; decide⟩
  · rintro ⟨y, hy, e⟩
    have hs : s ∈ allowed (fun w y => tells y = w) {tells s} := fun w hw => (Finset.mem_singleton.1 hw).symm
    have hy' : y ∈ allowed (fun w y => tells y = w) {tells s} := fun w hw => hy.trans (Finset.mem_singleton.1 hw).symm
    cases h : reads d s <;> cases h' : reads d y
    · exact absurd (h'.trans h.symm) e
    · exact ⟨⟨y, hy', h'⟩, ⟨s, hs, h⟩⟩
    · exact ⟨⟨s, hs, h⟩, ⟨y, hy', h'⟩⟩
    · exact absurd (h'.trans h.symm) e

/-- **1. What the clause needs of the group.** It shuts out the difference exactly when some member is, at some step, left as it was by every
common turn of the two starts. -/
theorem it_shuts_out_the_difference_iff {D : Type*} (reads : D → Move → Bool) :
    ¬ EveryMemberOpen reads byDifference ↔ ∃ d s, ∀ t, reads d (s.1 + t, s.2.1 + t, s.2.2) = reads d s := by
  unfold EveryMemberOpen
  simp only [no_side_iff, same_difference]
  constructor
  · intro h
    by_contra c
    refine h fun s d => ?_
    by_contra k
    exact c ⟨d, s, fun t => by by_contra n; exact k ⟨_, ⟨t, rfl⟩, n⟩⟩
  · rintro ⟨d, s, h⟩ o
    obtain ⟨y, ⟨t, rfl⟩, n⟩ := o s d
    exact n (h t)

/-- **2. And of the sum:** exactly when some member is, at some step, left as it was by every turn of the one with the other turned back as far,
whoever steps. -/
theorem it_shuts_out_the_sum_iff {D : Type*} (reads : D → Move → Bool) :
    ¬ EveryMemberOpen reads bySum ↔ ∃ d s, ∀ t v, reads d (s.1 + t, s.2.1 - t, v) = reads d s := by
  unfold EveryMemberOpen
  simp only [no_side_iff, same_sum]
  constructor
  · intro h
    by_contra c
    refine h fun s d => ?_
    by_contra k
    exact c ⟨d, s, fun t v => by by_contra n; exact k ⟨_, ⟨t, v, rfl⟩, n⟩⟩
  · rintro ⟨d, s, h⟩ o
    obtain ⟨y, ⟨t, v, rfl⟩, n⟩ := o s d
    exact n (h t v)

/-- **3. B02 does not say which.** Each of the two groups is complete, and every combination of sides is held by exactly one step. The sum leaves
every member of either open. The difference leaves every member of the first open, and not of the second. So the clause passes the
difference with the one group and shuts it out with the other. -/
theorem B02_does_not_choose :
    (Function.Bijective fun s i => withTheEnd i s) ∧ (Function.Bijective fun s i => withWho i s) ∧
    EveryMemberOpen withTheEnd bySum ∧ EveryMemberOpen withWho bySum ∧
    EveryMemberOpen withTheEnd byDifference ∧ ¬ EveryMemberOpen withWho byDifference := by
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨by decide, by decide⟩, (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide, by decide⟩,
    ?_, ?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨d, s, k⟩ := (it_shuts_out_the_sum_iff _).1 h
    revert k; revert d s; decide
  · by_contra h
    obtain ⟨d, s, k⟩ := (it_shuts_out_the_sum_iff _).1 h
    revert k; revert d s; decide
  · by_contra h
    obtain ⟨d, s, k⟩ := (it_shuts_out_the_difference_iff _).1 h
    revert k; revert d s; decide
  · exact (it_shuts_out_the_difference_iff _).2 ⟨4, (0, 0, true), by decide⟩

variable {m n : ℕ} {X : Type*}

/-- **4. Said so, it is the sum,** and only the sum. -/
theorem of_the_two_it_is_the_sum [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) : IsSum r ↔ WhatOneHasDoneIsOpen r := by
  constructor
  · rintro s ⟨x, w⟩ t b
    refine ⟨((fun i => x.1 i + t, fun j => x.2 j - t), b), Prod.ext ((s _ _).2 fun i j => ?_) ((s _ _).2 fun i j => ?_), fun i => rfl, rfl⟩
    · show x.1 i + t + (x.2 j - t) = x.1 i + x.2 j; ring
    · cases b <;> cases w
      · show x.1 i + t + 0 + (x.2 j - t + 1) = x.1 i + 0 + (x.2 j + 1); ring
      · show x.1 i + t + 0 + (x.2 j - t + 1) = x.1 i + 1 + (x.2 j + 0); ring
      · show x.1 i + t + 1 + (x.2 j - t + 0) = x.1 i + 0 + (x.2 j + 1); ring
      · show x.1 i + t + 1 + (x.2 j - t + 0) = x.1 i + 1 + (x.2 j + 0); ring
  · intro o
    refine (joint_in_what_they_do r h).2 fun s => ?_
    obtain ⟨y, hy, _, y1⟩ := o s 0 true
    obtain ⟨z, hz, _, z1⟩ := o s 0 false
    exact ⟨⟨y, fun w hw => hy.trans (Finset.mem_singleton.1 hw).symm, y1⟩, ⟨z, fun w hw => hz.trans (Finset.mem_singleton.1 hw).symm, z1⟩⟩

end APFBuilder.WhichGroup
