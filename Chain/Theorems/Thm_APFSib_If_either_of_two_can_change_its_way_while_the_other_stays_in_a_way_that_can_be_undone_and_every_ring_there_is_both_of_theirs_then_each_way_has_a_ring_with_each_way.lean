/-
name: APFSib_If_either_of_two_can_change_its_way_while_the_other_stays_in_a_way_that_can_be_undone_and_every_ring_there_is_both_of_theirs_then_each_way_has_a_ring_with_each_way
title: If either of two can change its way while the other stays in a way that can be undone and every ring there is both of theirs then each way has a ring with each way
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, what can be undone (Closet sib/Research/What_can_be_undone_2026-12-23), 23 December 2026, 17:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 something_stays_something, in_every_case, something_iff, each_with_each: no label is followed on a ring, and no number of rings is asked.
 with_a_ring_of_ones_own_it_leaks, on_the_diagonal_it_cannot_be_undone: the controls.
note: That every ring is both of theirs, and that such changes are to be had, are premises. P10 is not claimed derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatCanBeUndoneAndLeavesNothingAsNothingAndAllThatIsAtThePlaceForOneWayOfEach
import Theorems.Thm_APFSib_If_a_change_of_two_ways_of_either_is_a_rearrangement_of_the_rings_there_that_leaves_the_other_then_from_one_shared_ring_each_way_has_a_ring_with_each_and_as_many
import Definitions.Def_APFSib_AChangeOfOnesOwnWaysTakenAtThePlace

set_option autoImplicit false

namespace APFSib.WhatCanBeUndone

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere APFSib.AtOnePlace

variable {A B ι S : Type}

/-- **1. What can be undone never makes something into nothing.** -/
theorem something_stays_something {nothing s s' : S} (u : Undoable nothing s s') (n : s ≠ nothing) : s' ≠ nothing := by
  obtain ⟨h, back, r, z, e⟩ := u
  intro c
  have p := r s
  have q := r nothing
  rw [e, c] at p
  rw [z] at q
  exact n (p.symm.trans q)

/-- **2. So if something is there in one case, something is there in every case.** `There k l` is all that is at the place with the one in way `k` and the
other in way `l`. Either may go from any of its ways to any other while the other stays. -/
theorem in_every_case (nothing : S) (There : A → B → S) (mine : ∀ k k' l, Undoable nothing (There k l) (There k' l))
    (yours : ∀ k l l', Undoable nothing (There k l) (There k l')) {k₀ : A} {l₀ : B} (seed : There k₀ l₀ ≠ nothing) (k : A) (l : B) : There k l ≠ nothing :=
  something_stays_something (yours k l₀ l) (something_stays_something (mine k₀ k l₀) seed)

variable [DecidableEq A] [DecidableEq B] [DecidableEq ι] [Fintype ι]

/-- Something is there exactly when the two ways have a ring. -/
theorem something_iff (a : ι → A) (b : ι → B) (q : ι → Stand) (x y : A → B → Stand) (k : A) (l : B) :
    there a b q x y k l ≠ 0 ↔ ∃ r, a r = k ∧ b r = l := by
  have one : together ({(k, x k l)} : Family A) ({(l, y k l)} : Family B) = {((k, l), on (x k l) (y k l))} := by simp [together]
  constructor
  · intro h
    by_contra n
    push Not at n
    refine h ?_
    rw [there, one, drawn]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Multiset.filter_singleton, if_neg, Multiset.empty_eq_zero, Multiset.map_zero]
    exact fun e => n r (Prod.ext_iff.1 e).1.symm (Prod.ext_iff.1 e).2.symm
  · rintro ⟨r, rfl, rfl⟩ e
    have z := APFSib.AtOnePlace.its_number a b q (together ({(a r, x (a r) (b r))} : Family A) ({(b r, y (a r) (b r))} : Family B)) r
    rw [there] at e
    rw [e, number_zero, one, number_one, if_pos rfl] at z
    exact (by decide : ∀ c s : Stand, (0 : GaussianInt) ≠ num c * num s) _ _ z

/-- **3. Each way has a ring with each way.** Every ring there is both of theirs, there is one at all, and either can change its way while the other stays, in
a way that can be undone. -/
theorem each_with_each [Nonempty ι] (a : ι → A) (b : ι → B) (q : ι → Stand) (x y : A → B → Stand)
    (mine : ∀ k k' l, Undoable 0 (there a b q x y k l) (there a b q x y k' l))
    (yours : ∀ k l l', Undoable 0 (there a b q x y k l) (there a b q x y k l')) (k : A) (l : B) : ∃ r, a r = k ∧ b r = l := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  exact (something_iff a b q x y k l).1
    (in_every_case 0 (there a b q x y) mine yours ((something_iff a b q x y (a r) (b r)).2 ⟨r, rfl, rfl⟩) k l)

/-- **4. Control: a ring of one's own lets it leak away.** Ring `false` is both of theirs, at my way `false`; ring `true` is of my way `true` and is mine alone.
My change of way can be undone, leaves nothing as nothing, and something is there in every case. Yet my way `true` has no ring with yours. -/
theorem with_a_ring_of_ones_own_it_leaks :
    ∃ (a : Bool → Option Bool) (b : Bool → Option Unit) (There : Bool → Unit → Finset Bool),
      (∀ k l r, r ∈ There k l ↔ a r = some k ∧ (b r = some l ∨ b r = Option.none)) ∧
      (∀ k k' l, Undoable ∅ (There k l) (There k' l)) ∧ (∀ k l, There k l ≠ ∅) ∧ ¬ ∃ r, a r = some true ∧ b r = some () := by
  refine ⟨some, fun r => if r then Option.none else some (), fun k _ => {k}, ?_, ?_, ?_, ?_⟩
  · decide
  · intro k k' l
    refine ⟨fun s => s.map (Equiv.swap k k').toEmbedding, fun s => s.map (Equiv.swap k k').toEmbedding, fun u => ?_, by simp, by simp⟩
    ext r; simp [Finset.mem_map_equiv]
  · decide
  · decide

/-- **5. Control: the diagonal.** Where my first way goes only with your first, my change of way would make something into nothing. It could not be undone. -/
theorem on_the_diagonal_it_cannot_be_undone (q : Bool → Stand) (x y : Bool → Bool → Stand) :
    ¬ Undoable 0 (there (fun r : Bool => r) (fun r : Bool => r) q x y true true) (there (fun r : Bool => r) (fun r : Bool => r) q x y false true) := by
  intro u
  obtain ⟨r, e, e'⟩ := (something_iff _ _ q x y false true).1 (something_stays_something u ((something_iff _ _ q x y true true).2 ⟨true, rfl, rfl⟩))
  rw [e] at e'; cases e'

end APFSib.WhatCanBeUndone
