/-
name: APFVoid_With_both_flights_offered_at_each_place_just_one_whole_word_runs_and_a_balanced_partner_hides_every_family_of_the_other_side_in_the_finished_room
title: With both flights offered at each place just one whole word runs, and a balanced partner hides every family of the other side in the finished room
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. present, only, one, after: no computed sign is given to the offers.
 2. balanced: a partner of one mark and its reverse.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordsOfferedForAListOfPairs
import Theorems.Thm_APFVoid_The_answer_is_a_fixed_form_of_the_two_signed_counts_of_each_family_and_two_reference_trials_tell_exactly_what_all_partners_together_can_tell
import Definitions.Def_APFVoid_TheTwoSignedCountsOfAFamily

set_option autoImplicit false

noncomputable section

namespace Astra.Offered096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open OccupiedFlight (charge)

open EmissionMultiplicity (source W)

open TwoInputs096 (Pair lamp)

open JointFlight096 (Slot pick leg route)

open JointReading096 (finalRoom grid Family J)

theorem present (l : List Slot) : Menu l (route l) := by
  induction l with
  | nil => exact .start
  | cons s ss ih =>
    cases s with
    | none => exact .skip ih
    | some p => exact .offer p (lamp p) ih

theorem only {l : List Slot} {w : W} (m : Menu l w) {z : Room}
    (run : Executes step w source z) : w=route l := by
  induction m generalizing z with
  | start => rfl
  | skip h ih =>
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp run
    rw [ih pre]; rfl
  | offer p u h ih =>
    obtain ⟨s,pre,trial⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨_,start,_⟩ := (executes_append step _ _ _ _).mp trial
    obtain ⟨t,test,_⟩ := (executes_append step _ _ _ _).mp start
    have hu := ((JointFlight096.select p u s t).mp test).1
    rw [hu,ih pre]; rfl

theorem one (l : List Slot) :
    ∃! w : W, Menu l w ∧ Executes step w source (finalRoom l) ∧ charge w=keys := by
  exact ⟨route l,⟨present l,JointFlight096.whole l⟩,fun _ h => only h.1 h.2.1⟩

theorem after (C : NNReal) (l : List Slot) {g : Ctx} (tail : Word Fr gTwo g) :
    (∃ w : W, Menu l w ∧ InClass C gTwo source ⟨g,w.append tail⟩) ↔
    InClass C gTwo source ⟨g,(route l).append tail⟩ := by
  constructor
  · rintro ⟨w,m,h⟩
    obtain ⟨_,run⟩ := h.1
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp run
    rwa [only m pre] at h
  · exact fun h => ⟨route l,present l,h⟩

/-- Even allowing only a nonempty mate, one fixed balanced family hides
    every input in the identical full room. Thus no varying information
    about one input alone can be read uniformly independently of its mate. -/
theorem balanced (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ) (hn : 2≤n) (hm : 2≤m)
    (a b : Family) (ha : a.length≤n) (hb : b.length≤m) :
    finalRoom (grid n m a [0,2])=finalRoom (grid n m [] []) ∧
    finalRoom (grid n m [0,2] b)=finalRoom (grid n m [] []) := by
  constructor
  · rw [JointReading096.raw C ok n m a [0,2] [] [] ha hm (by simp) (by simp)]
    exact (TwoFamilies096.cancelRight C ok n m a 0).trans (by rw [JointReading096.pairs C ok]; rfl)
  · rw [JointReading096.raw C ok n m [0,2] b [] [] hn hb (by simp) (by simp)]
    exact (TwoFamilies096.cancelLeft C ok n m 0 b).trans (by rw [JointReading096.pairs C ok]; rfl)

end Astra.Offered096
