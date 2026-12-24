/-
name: APFSib_Two_at_one_place_in_that_sense_are_two_members_of_one_context_and_where_no_two_rings_are_of_the_same_two_ways_the_rings_are_the_pairs_of_ways
title: Two at one place in that sense are two members of one context, and where no two rings are of the same two ways the rings are the pairs of ways
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 onto_the_pairs, one_for_each_pair, and_back.
note: Ring 0, full capacity and the runs of record 257 are not in it. The source file is TwoMembers, named apart here from the module of row 4266. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_What_is_there_is_the_pairs_of_two_numbers_and_nothing_more_exactly_when_no_ring_is_ones_alone_and_each_way_of_the_one_has_a_ring_with_each_way_of_the_other
import Definitions.Def_APFSib_TwoAtOnePlaceWithEveryRingBothOfTheirsAndEachWayWithEach

set_option autoImplicit false

namespace APFSib.TwoMembers

open APFSib.EveryRing

variable {A B ι : Type}

/-- **1. Every ring is of one pair of ways, and every pair has one.** -/
theorem onto_the_pairs {a : ι → Option A} {b : ι → Option B} (h : TwoAtOnePlace a b) :
    ∃ f : ι → A × B, (∀ r, a r = some (f r).1 ∧ b r = some (f r).2) ∧ Function.Surjective f := by
  refine ⟨fun r => ((a r).get (h.1 r).1, (b r).get (h.1 r).2), fun r => ⟨(Option.some_get _).symm, (Option.some_get _).symm⟩, ?_⟩
  rintro ⟨k, l⟩
  obtain ⟨r, e, e'⟩ := h.2 k l
  exact ⟨r, Prod.ext (by simp [e]) (by simp [e'])⟩

/-- **2. With no two rings of the same two ways, the rings are the pairs:** m·n of them, one member's index with the other's. -/
theorem one_for_each_pair {a : ι → Option A} {b : ι → Option B} (h : TwoAtOnePlace a b) (d : ∀ r r', a r = a r' → b r = b r' → r = r') :
    ∃ e : ι ≃ A × B, ∀ r, a r = some (e r).1 ∧ b r = some (e r).2 := by
  obtain ⟨f, m, s⟩ := onto_the_pairs h
  refine ⟨Equiv.ofBijective f ⟨fun r r' e => d r r' ?_ ?_, s⟩, m⟩
  · rw [(m r).1, (m r').1, e]
  · rw [(m r).2, (m r').2, e]

/-- **3. And back:** where the rings are the pairs, the two are at one place. -/
theorem and_back {a : ι → Option A} {b : ι → Option B} (e : ι ≃ A × B) (m : ∀ r, a r = some (e r).1 ∧ b r = some (e r).2) : TwoAtOnePlace a b :=
  ⟨fun r => by simp [(m r).1, (m r).2], fun k l => ⟨e.symm (k, l), by simp [(m _).1], by simp [(m _).2]⟩⟩

end APFSib.TwoMembers
