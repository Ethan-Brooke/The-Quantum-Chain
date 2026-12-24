/-
name: APFSEO_With_both_listed_cells_drawn_a_turn_of_one_ring_alone_is_as_free_as_the_common_turn_so_nothing_of_the_four_outputs_but_a_constant_is_kept_by_every_free_word
title: With both listed cells drawn a turn of one ring alone is as free as the common turn, so nothing of the four outputs but a constant is kept by every free word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. data_tracks, no_added_record, lit_example: the turn of one ring, guarded.
 2. only_constant, protection_iff: what is kept by all of them.
 3. two_actions: the one keeps the tie and the other changes it.
note: So no added charge does not mean that a relation is kept. On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatEveryFreeWordKeeps
import Theorems.Thm_APFSEO_With_both_listed_cells_drawn_a_wire_that_asks_them_first_turns_the_pair_together_any_number_of_times_with_no_new_charge_and_the_cells_as_they_were
import Definitions.Def_APFSEO_AWireThatActsOnlyWhenBothListedCellsAreDrawn

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

theorem data_tracks (z : Mem) (o : PairState) (t : tracks z o) (h : lit z = true) :
    tracks (justData z) (turn.act o) := by
  apply inside _ _ _ (rActs _ _ t)
  intro j
  rw [justData,gate_values,h]
  rfl

theorem lit_example (o : PairState) : ∃ z, tracks z o ∧ lit z = true := by
  obtain ⟨r,e⟩ := ofMarks.every 1 o
  let z : Mem := (fun _ => Form.cross .blank,(pack r).2)
  exact ⟨z,inside (pack r) z o ⟨r,all_pairs _,e⟩ (fun _ => rfl),rfl⟩

theorem no_added_record (v : Wire2) :
    charge (actOnce v) = ∅ := by
  change APFMark.Words.keptFrag G G G (.wire G (gate v)) ∪ ∅ = _
  rw [no_charge,Finset.empty_union]

/-- These two specific one-wire original actions are reversible on the four
    output bits. A raw question left invariant by both must be constant. -/
theorem only_constant (f : PairState → Bool)
    (common : ∀ o, f (advance o) = f o)
    (data : ∀ o, f (turn.act o) = f o) :
    ∀ o, f o = f (place agree) := by
  have e (o : PairState) : f o = f (place (relative o)) := by
    obtain ⟨n,h⟩ := representative_on_orbit o
    rw [← h]
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',common,← ih]
  have b (q : Rel) : f (place (cknock q)) = f (place q) := by
    rw [← data (place q),e (turn.act (place q)),turn_relative]
    have v : relative (place q) = q := every_combination_is_held _
    rw [v]
  have b1 : f (place plusQ) = f (place agree) := b agree
  have b2 : f (place opposed) = f (place plusQ) := by
    rw [← b plusQ]
    have u : cknock plusQ = opposed := by funext ⟨i,t⟩; cases t <;> rfl
    rw [u]
  have b3 : f (place minusQ) = f (place opposed) := b opposed
  intro o
  rw [e o]
  rcases four_rel (relative o) with h|h|h|h
  · rw [h]
  · rw [h,b2,b1]
  · rw [h,b1]
  · rw [h,b3,b2,b1]

/-- This ranges over the original words on marked memory. It is not a claim
    that each such word belongs to any narrower physical class of holds. -/
theorem protection_iff (f : PairState → Bool) :
    keptAgainstAll f ↔ ∀ o, f o = f (place agree) := by
  constructor
  · intro H
    apply only_constant f
    · intro o
      obtain ⟨z,t,h⟩ := lit_example o
      exact H z (nextState z) o _ (actOnce bothWire) h t (joint_tracks _ _ t h)
        (listed_fixed _ _) ⟨_,⟨trivial,rfl⟩,rfl⟩ (no_added_record _)
    · intro o
      obtain ⟨z,t,h⟩ := lit_example o
      exact H z (justData z) o _ (actOnce knockSecondWire) h t (data_tracks _ _ t h)
        (listed_fixed _ _) ⟨_,⟨trivial,rfl⟩,rfl⟩ (no_added_record _)
  · intro h z u o q _ _ _ _ _ _ _
    exact (h q).trans (h o).symm

/-- Even for every fixed input, the unchanged listed cells and the empty
    added charge do not prevent the single-ring intervention that flips the tie. -/
theorem two_actions (z : Mem) (o : PairState) (t : tracks z o) (h : lit z = true) :
    (∃ u v, Executes APFMark.Words.step v z u ∧ charge v = ∅ ∧ u.1 = z.1 ∧
      tracks u (advance o) ∧ tied (raw u) = tied o ∧ driveAt 0 (raw u) = !driveAt 0 o) ∧
    (∃ u v, Executes APFMark.Words.step v z u ∧ charge v = ∅ ∧ u.1 = z.1 ∧
      tracks u (turn.act o) ∧ tied (raw u) = !tied o) := by
  have a := joint_tracks _ _ t h
  have b := data_tracks _ _ t h
  refine ⟨⟨nextState z,actOnce bothWire,⟨_,⟨trivial,rfl⟩,rfl⟩,
    no_added_record _,listed_fixed _ _,a,?_⟩,
    ⟨justData z,actOnce knockSecondWire,⟨_,⟨trivial,rfl⟩,rfl⟩,
    no_added_record _,listed_fixed _ _,b,?_⟩⟩
  · rw [raw_out _ _ a,tie_fixed,flip_drive]
    exact ⟨rfl,rfl⟩
  · rw [raw_out _ _ b,intervention_changes_tie]

end ReentryStudy
