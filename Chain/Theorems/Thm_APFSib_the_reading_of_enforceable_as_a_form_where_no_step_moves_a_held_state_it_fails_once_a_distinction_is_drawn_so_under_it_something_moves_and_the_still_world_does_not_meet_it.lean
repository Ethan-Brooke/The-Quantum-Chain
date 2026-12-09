/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_reading_of_enforceable_as_a_form_where_no_step_moves_a_held_state_it_fails_once_a_distinction_is_drawn_so_under_it_something_moves_and_the_still_world_does_not_meet_it
title: The reading of "enforceable" as a form. Where no step moves a held state it fails as soon as one
 distinction is drawn. So under it, with one distinction drawn, something moves. And the still world does not
 meet it, for steps that its words carry out.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's "type it" of 2026-12-03, 09:29 Pacific. CHAIN, version 2, section 7,
 form (b), whose two steps "by hand" this file types in part. Records 86, 88 and 89 of 2026-12-02. The
 builder's MaintainsAgainst and his pass 184 of 2026-11-25. The still world (APFOne.StillWorld) and its
 no_word_moves_any_raw_state. This seat's rows 280 and 282.
status: PROVED from the files named. The steps, the held states and the family of distinctions are SUPPLIED as
 data. "Distinctions are actually drawn" (B06) is used only as: the family is not empty.
statement: in words.
 1. Some step would turn a distinction exactly when doing nothing does not maintain it.
 2. Where no step of the class moves a held state, no distinction is one that some step would turn.
 3. So there the reading fails as soon as one distinction is in the family.
 4. Under the reading, with one distinction in the family, some step moves a held state.
 5. In the still world no distinction is one that a step its words carry out would turn, whatever is held.
 6. So the still world, with any family that is not empty, does not meet the reading for such steps.
note: What it does not show. That the steps of a context of the inputs are what its words carry out. That the
 step which turns a side turns it at every step, or keeps no record. Anything of the mark. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_SomeStepWouldTurnADistinctionAndEveryDistinctionIsOneThatSomeStepWouldTurn
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Theorems.Thm_APFOne_the_still_world_meets_the_proposed_form_of_the_reduced_B06_on_words

set_option autoImplicit false

namespace APFSib.Enforceable

open APFPaper1.Continuation

/-- **Some step would turn a distinction exactly when doing nothing does not maintain it.** Record 89 beside
the builder's form of maintaining: to enforce is to do work. -/
theorem some_step_would_turn_a_distinction_exactly_when_doing_nothing_does_not_maintain_it
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool) :
    SomeStepWouldTurn steps held d ↔
      ¬ APFPaper1.Enforce.MaintainsAgainst steps held d (fun t x => t x) := by
  constructor
  · rintro ⟨t, ht, x, hx, hne⟩ hm
    exact hne (hm t ht x hx)
  · intro hm
    by_contra hno
    exact hm (fun t ht x hx => by
      by_contra hne
      exact hno ⟨t, ht, x, hx, hne⟩)

/-- **Where no step of the class moves a held state, no distinction is one that some step would turn.** -/
theorem where_no_step_moves_a_held_state_no_distinction_is_one_that_some_step_would_turn
    {X : Type*} (steps : Set (X → X)) (held : X → Prop)
    (hstill : ∀ t ∈ steps, ∀ x, held x → t x = x) (d : X → Bool) :
    ¬ SomeStepWouldTurn steps held d := by
  rintro ⟨t, ht, x, hx, hne⟩
  exact hne (by rw [hstill t ht x hx])

/-- **So there the reading fails as soon as one distinction is in the family.** -/
theorem where_no_step_moves_a_held_state_the_reading_fails_as_soon_as_one_distinction_is_drawn
    {X : Type*} (steps : Set (X → X)) (held : X → Prop)
    (hstill : ∀ t ∈ steps, ∀ x, held x → t x = x) (dist : Set (X → Bool)) (hdrawn : dist.Nonempty) :
    ¬ EveryDistinctionIsOneThatSomeStepWouldTurn steps held dist := by
  intro h
  obtain ⟨d, hd⟩ := hdrawn
  exact where_no_step_moves_a_held_state_no_distinction_is_one_that_some_step_would_turn steps held hstill d
    (h d hd)

/-- **Under the reading, with one distinction in the family, some step moves a held state.** -/
theorem under_the_reading_with_one_distinction_drawn_some_step_moves_a_held_state
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (dist : Set (X → Bool))
    (hread : EveryDistinctionIsOneThatSomeStepWouldTurn steps held dist) (hdrawn : dist.Nonempty) :
    ∃ t ∈ steps, ∃ x, held x ∧ t x ≠ x := by
  obtain ⟨d, hd⟩ := hdrawn
  obtain ⟨t, ht, x, hx, hne⟩ := hread d hd
  exact ⟨t, ht, x, hx, fun h => hne (by rw [h])⟩

/-- **In the still world no distinction is one that a step its words carry out would turn.** Whatever is
held, and whatever the distinction. -/
theorem in_the_still_world_no_distinction_is_one_that_a_step_its_words_carry_out_would_turn
    (held : APFOne.StillWorld.St → Prop) (d : APFOne.StillWorld.St → Bool) :
    ¬ SomeStepWouldTurn
      {t : APFOne.StillWorld.St → APFOne.StillWorld.St |
        ∀ x, ∃ (g h : Fin 3) (W : Word APFOne.StillWorld.Fr g h),
          Executes APFOne.StillWorld.step W x (t x)} held d :=
  where_no_step_moves_a_held_state_no_distinction_is_one_that_some_step_would_turn _ held
    (fun t ht x _ => by
      obtain ⟨g, h, W, hW⟩ := ht x
      exact APFOne.StillWorld.no_word_moves_any_raw_state W x (t x) hW) d

/-- **So the still world, with any family that is not empty, does not meet the reading for such steps.** -/
theorem the_still_world_with_one_distinction_drawn_does_not_meet_the_reading_for_steps_its_words_carry_out
    (held : APFOne.StillWorld.St → Prop) (dist : Set (APFOne.StillWorld.St → Bool))
    (hdrawn : dist.Nonempty) :
    ¬ EveryDistinctionIsOneThatSomeStepWouldTurn
      {t : APFOne.StillWorld.St → APFOne.StillWorld.St |
        ∀ x, ∃ (g h : Fin 3) (W : Word APFOne.StillWorld.Fr g h),
          Executes APFOne.StillWorld.step W x (t x)} held dist := by
  intro h
  obtain ⟨d, hd⟩ := hdrawn
  exact in_the_still_world_no_distinction_is_one_that_a_step_its_words_carry_out_would_turn held d (h d hd)

end APFSib.Enforceable
