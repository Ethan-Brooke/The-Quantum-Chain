/-
name: APFSEO_A_question_answered_yes_leaves_a_mark_that_stays_while_the_rings_turn_on_though_the_thing_it_said_may_no_longer_be_true
title: A question answered yes leaves a mark that stays while the rings turn on, though the thing it said may no longer be true
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. writes, leaves_inside, screen_key, screen_charge: the answer on the first listed cell, at one unit.
 2. same_profile, same_after_screen: with the cells already drawn, a yes changes nothing that may follow.
 3. live_read, matched: the drive's yes goes false at the next turn, and the yes that the drives differ stays true.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheQuestionWhetherTheTwoDrivesDiffer
import Theorems.Thm_APFSEO_With_both_listed_cells_drawn_a_turn_of_one_ring_alone_is_as_free_as_the_common_turn_so_nothing_of_the_four_outputs_but_a_constant_is_kept_by_every_free_word
import Definitions.Def_APFSEO_WhatEveryFreeWordKeeps

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

open MobiusStudy

theorem writes (P : PairState → Bool) (z : Mem) :
    value ((sampled P z).1 0) = P (raw z) := test_correct P z

theorem leaves_inside (P : PairState → Bool) (z : Mem) :
    (sampled P z).2 = z.2 := by
  funext j
  fin_cases j <;> rfl

/-- The answer screen pays at place 0 even on an input where no value changes.
    A constant answer is included. This is a property of this implementation. -/
theorem screen_key (P : PairState → Bool) :
    APFMark.Words.keptFrag G G G (.wire G (screen P)) = {0} := by
  ext i
  rw [APFMark.Words.what_a_wire_keeps,Finset.mem_singleton]
  change (∃ z : Mem, sideAt G.dims G.content i (sampled P z) ≠ sideAt G.dims G.content i z) ↔ _
  fin_cases i
  · refine iff_of_true ?_ rfl
    let z : Mem := (fun _ => normal (!(P (fun _ => true))),fun _ => Form.cross .blank)
    have a : raw z = (fun _ => true) := by
      funext ⟨j,b⟩
      fin_cases j <;> cases b <;> rfl
    refine ⟨z,?_⟩
    change (value ((sampled P z).1 0) || !value ((sampled P z).2 0)) ≠
      (value (normal (!(P (fun _ => true)))) || !true)
    rw [writes,leaves_inside,a,value_normal']
    change (P (fun _ => true) || !true) ≠ _
    cases P (fun _ => true) <;> decide
  · refine iff_of_false ?_ (by decide)
    rintro ⟨z,h⟩
    exact h rfl

theorem screen_charge (P : PairState → Bool) (w : W) :
    charge (checkThen P w) = {0} ∪ charge w := by
  change APFMark.Words.keptFrag G G G (.wire G (screen P)) ∪
    (APFMark.Words.keptFrag G G G (.read G 0) ∪ charge w) = _
  rw [screen_key,APFMark.Words.a_reading_keeps_no_record,Finset.empty_union]

theorem same_profile (P : PairState → Bool) (z : Mem) (o : PairState)
    (t : tracks z o) (h : lit z = true) (p : P o = true) :
    APFMark.Words.InClass G (sampled P z) = APFMark.Words.InClass G z := by
  apply (APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell G _ _).mpr
  constructor
  · intro i
    fin_cases i
    · have l : value (z.1 0) = true := (Bool.and_eq_true _ _ |>.mp h).1
      exact ((writes P z).trans ((congrArg P (raw_out _ _ t)).trans p)).trans l.symm
    · rfl
  · intro j
    rw [leaves_inside]

theorem same_after_screen (P : PairState → Bool) (z : Mem) (o : PairState)
    (t : tracks z o) (h : lit z = true) (p : P o = true) (w : W) :
    WireCheck.follows z (checkThen P w) ↔ WireCheck.follows z w := by
  rw [check_iff,raw_out _ _ t,p]
  unfold WireCheck.follows
  rw [same_profile _ _ _ t h p]
  simp

theorem live_read (P : PairState → Bool) (z : Mem) (o : PairState)
    (t : tracks z o) (h : lit z = true) (p : P o = true) (n : ℕ) :
    let u := nextState^[n] (sampled P z)
    Executes APFMark.Words.step (checkThen P (path n)) z u ∧
    WireCheck.follows z (checkThen P (path n)) ∧
    charge (checkThen P (path n)) = {0} ∧
    tracks (sampled P z) o ∧ lit (sampled P z) = true ∧
    tracks u (advance^[n] o) ∧ lit u = true ∧ u.1 = (sampled P z).1 := by
  intro u
  have a := sample_tracks P _ _ t
  have b : value ((sampled P z).1 0) = true := by rw [writes,raw_out _ _ t,p]
  have c : lit (sampled P z) = true := by
    unfold lit
    rw [b]
    exact (Bool.and_eq_true _ _ |>.mp h).2
  have e : Executes APFMark.Words.step (checkThen P (path n)) z u :=
    ⟨_,⟨trivial,rfl⟩,_,⟨b,rfl⟩,path_run _ _⟩
  refine ⟨e,(APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr ⟨_,e⟩,
    ?_,a,c,iterates _ _ a c n,(same_lit _ _).trans c,same_list _ _⟩
  rw [screen_charge,path_empty,Finset.union_empty]

/-- Both tests are positive on the very same balanced input. The pointwise
    facts separate retaining a displayed result from retaining its current truth. -/
theorem matched :
    ∃ z : Mem, lit z = true ∧ tracks z (place plusQ) ∧
      Balanced (representative (relative (raw z))) ∧
      ∀ P ∈ ([driveAt 0,different] : List (PairState → Bool)),
        (∀ w, WireCheck.follows z (checkThen P w) ↔ WireCheck.follows z w) ∧
        ∀ n : ℕ, let u := nextState^[n] (sampled P z)
          Executes APFMark.Words.step (checkThen P (path n)) z u ∧
          charge (checkThen P (path n)) = {0} ∧
          value (u.1 0) = true ∧
          Balanced (representative (relative (raw u))) ∧
          different (raw u) = true ∧
          driveAt 0 (raw u) = (Bool.not^[n] true) := by
  obtain ⟨z,t,h⟩ := lit_example (place plusQ)
  refine ⟨z,h,t,?_,?_⟩
  · rw [raw_out _ _ t,balance_iff]
    decide
  intro P hp
  have p : P (place plusQ) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide
  refine ⟨same_after_screen _ _ _ t h p,?_⟩
  intro n u
  obtain ⟨e,_,a,_,_,b,_,d⟩ := live_read _ _ _ t h p n
  have c : tied (advance^[n] (place plusQ)) = false := by
    exact ((orbit_criterion _ _ _ _).mp (runs_together 0 (place plusQ)) n).trans (by decide)
  have j (k : ℕ) : driveAt 0 (advance^[k] (place plusQ)) = Bool.not^[k] true := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',flip_drive,ih,Function.iterate_succ_apply']
  have du : u.1 = (sampled P z).1 := d
  have eu : raw u = advance^[n] (place plusQ) := raw_out _ _ b
  refine ⟨e,a,?_,?_,?_,?_⟩
  · rw [du,writes,raw_out _ _ t,p]
  · rw [eu,balance_iff,c]
  · rw [eu,different,c]
    rfl
  · rw [eu,j]

end ReentryStudy
