/-
name: APFSib_A_step_of_all_of_the_one_is_the_same_act_on_everything_there_as_a_step_of_all_of_the_other_exactly_when_no_ring_is_ones_alone
title: A step of all of the one is the same act on everything there as a step of all of the other exactly when no ring is ones alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 one_act_iff, one_way_is_not_a_step: a turn of one way of a side is not its step.
note: P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AllTheRingsOfASideAndTheRingsOfOneOfItsWays
import Theorems.Thm_APFSib_If_each_way_of_the_one_has_a_ring_with_each_way_of_the_other_then_two_families_of_pairs_stand_alike_on_the_rings_exactly_when_they_have_the_same_number_for_every_pair
import Definitions.Def_APFSib_WhatTwoHoldTogetherDrawnOnRingsThatAreBothOfTheirs

set_option autoImplicit false

namespace APFSib.EverybodysRing

open APFSib.Proposition APFSib.PutTogether APFBuilder.TheCommonKnock651

variable {A ι : Type}

/-- **1. My step is the very same act as yours, of everything there, exactly when no ring is one's alone.** A ring of neither may be there. -/
theorem one_act_iff {B : Type} (a : ι → Option A) (b : ι → Option B) :
    (∀ q, turn (allOf a) q = turn (allOf b) q) ↔ ∀ r, (a r).isSome = (b r).isSome := by
  constructor
  · intro h r
    have e := congrFun (h fun _ => rest) r
    rw [at_a_ring, at_a_ring] at e
    exact (by decide : ∀ p q : Bool, (if p then knock rest else rest) = (if q then knock rest else rest) → p = q) _ _ e
  · intro h q; rw [show allOf a = allOf b from funext h]

/-- **2. A turn of one way of mine is not my step,** and is no step of yours, wherever a ring of another way of mine is yours too. -/
theorem one_way_is_not_a_step [DecidableEq A] {B : Type} (a : ι → Option A) (b : ι → Option B) (k k' : A) (n : k' ≠ k) (r : ι) (m : a r = some k')
    (y : (b r).isSome = true) (q : Rings ι) : turn (oneWay a k) q ≠ turn (allOf b) q := by
  intro e
  have h := congrFun e r
  rw [at_a_ring, at_a_ring] at h
  have o : oneWay a k r = false := by simp [oneWay, m, n]
  rw [o, show allOf b r = true from y] at h
  exact (by decide : ∀ s : Stand, s ≠ knock s) _ h

end APFSib.EverybodysRing
