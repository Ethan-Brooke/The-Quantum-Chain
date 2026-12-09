/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_sentence_and_a_keeper_of_the_ruled_kind_give_the_wave_without_end_with_no_hinge_the_basements_crossing_gives_the_sentence_and_the_sentence_gives_the_hinge_only_with_more
title: The join of the sentence to the wave under the ruling of 25 November, with no hinge
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 15:54 Pacific, a direction and no ruling. The
 builder's files of 25 November on the wave (passes 188 to 190), whose definitions and two small theorems are
 used. This seat's file of noon today from the sentence to the wave, and its file of 2 December on a
 distinction's re-entry. The basement block of FOUNDATION_INPUTS at 2026-11-28.1, read and not edited.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs. The sentence, the keeper and the crossing are named hypotheses.
statement: in words. The sentence: at each held state some step would turn the distinction. A keeper of the
 ruled kind: it puts a held state back up to a change the perturbations cannot see, the builder's typing of
 the ruling of 25 November. Part 1. Such a keeper maintains the distinction and keeps what is held held. Part
 2. Where one step would turn the distinction at one held state, such a keeper gives the wave without end
 from that state on that one step, each returned state being the held one up to an unseen change. So the
 sentence gives it from every held state, and the weaker form, some held state, gives the builder's own
 conclusion. No hinge is used, no form of a record, and no protocol that keeps none. Part 3. Where a
 distinction's re-entry crosses it and is one of the steps, the sentence holds, and the wave runs on the
 re-entry itself. Part 4. The sentence gives the hinge at each held state where what does not draw a
 distinction leaves its side as the perturbation put it. With a protocol that does not draw it, the two are
 one. So the builder's wave under the ruled reading runs with the sentence in place of his hinge. Part 5,
 a control. A keeper may put a side back and draw nothing: the sentence alone does not give the hinge. Part
 6. Given to the modulator, the two outputs turn a quarter at each change. Not derived here: the sentence,
 that a keeper of the ruled kind exists, that a re-entry is one of the steps, that the modulator reads the
 side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AtEachHeldStateSomeStepWouldTurnTheDistinction
import Definitions.Def_APFSib_SomeStepWouldTurnADistinctionAndEveryDistinctionIsOneThatSomeStepWouldTurn
import Theorems.Thm_APFPaper5_K1_under_the_ruled_reading_the_wave_without_end_follows_from_the_forms_on_file_and_a_hinge_said_only_of_all_that_is_held
import Theorems.Thm_APFSib_where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_it_is_knocked_over_and_brought_back_without_end_and_turns_the_modulator_a_quarter_each_time
import Theorems.Thm_APFSib_where_a_distinctions_re_entry_crosses_it_and_is_a_perturbation_whatever_maintains_it_draws_it_and_the_still_world_and_the_mark_worlds_records_and_sides_have_no_mark_that_re_enters

set_option autoImplicit false

namespace APFSib.SentenceToRuledWave

open LawsOfForm APFPaper1.Enforce APFPaper5.K1 APFSib.Enforceable

/-- The wave of the mark at an even step is its start, and at an odd step the other side. -/
theorem the_wave_of_the_mark_at_an_even_step_is_its_start_and_at_an_odd_step_the_other_side (b : Bool)
    (j : Nat) : oscillator b (2 * j) = b ∧ oscillator b (2 * j + 1) = !b := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    have h1 : oscillator b (2 * k + 1 + 1) = b := by
      show (!(oscillator b (2 * k + 1))) = b
      rw [ih.2]; exact Bool.not_not b
    refine ⟨by rw [e]; exact h1, ?_⟩
    show (!(oscillator b (2 * (k + 1)))) = !b
    rw [e, h1]

/-- Part 1. A keeper of the ruled kind maintains the distinction and keeps what is held held. -/
theorem a_keeper_that_puts_back_up_to_a_change_the_perturbations_cannot_see_maintains_the_distinction_and_keeps_what_is_held_held
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (p : P) (hC : PutsBackUpToUnseen pert held d after p) :
    MaintainsAgainst pert held d (after p) ∧ ∀ t ∈ pert, ∀ x, held x → held (after p t x) := by
  refine ⟨fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · obtain ⟨g, hg, e⟩ := hC t ht x hx
    rw [e]; exact hg.1 x
  · obtain ⟨g, hg, e⟩ := hC t ht x hx
    rw [e]; exact hg.2.1 x hx

/-- Part 2. One step that would turn the distinction at one held state, and a keeper of the ruled kind: the
wave without end from that state, on that one step. -/
theorem where_a_step_would_turn_a_distinction_at_a_held_state_a_keeper_of_the_ruled_kind_gives_the_wave_without_end_from_that_state_on_that_step
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (p : P) (hC : PutsBackUpToUnseen pert held d after p)
    (t : X → X) (ht : t ∈ pert) (x : X) (hx : held x) (hturn : d (t x) ≠ d x) :
    ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧
        (∃ g, UnseenByPerturbations pert held d g ∧ e j = g x) ∧
        d (e j) = oscillator (d x) (2 * j) ∧ d (t (e j)) = oscillator (d x) (2 * j + 1) := by
  have hun : ∀ j : Nat, ∃ g, UnseenByPerturbations pert held d g ∧ (after p t)^[j] x = g x := by
    intro j
    induction j with
    | zero => exact ⟨fun y => y, no_change_is_a_change_the_perturbations_cannot_see pert held d, rfl⟩
    | succ k ih =>
      obtain ⟨g, hg, eg⟩ := ih
      have hk : held ((after p t)^[k] x) := by rw [eg]; exact hg.2.1 x hx
      obtain ⟨g', hg', eg'⟩ := hC t ht _ hk
      refine ⟨fun y => g' (g y),
        two_changes_the_perturbations_cannot_see_taken_one_after_the_other_are_one_such pert held d g g'
          hg hg', ?_⟩
      rw [Function.iterate_succ_apply', eg', eg]
  have hb : d (t x) = !(d x) := by
    cases h1 : d (t x) <;> cases h2 : d x <;> simp_all
  refine ⟨fun j => (after p t)^[j] x, rfl, fun j => ?_⟩
  obtain ⟨g, hg, eg⟩ := hun j
  have osc := the_wave_of_the_mark_at_an_even_step_is_its_start_and_at_an_odd_step_the_other_side (d x) j
  refine ⟨?_, Function.iterate_succ_apply' _ _ _, ⟨g, hg, eg⟩, ?_, ?_⟩
  · show held ((after p t)^[j] x)
    rw [eg]; exact hg.2.1 x hx
  · show d ((after p t)^[j] x) = _
    rw [osc.1, eg]; exact hg.1 x
  · show d (t ((after p t)^[j] x)) = _
    rw [osc.2, eg, hg.2.2 t ht x, hg.1 (t x)]; exact hb

/-- Part 2. The sentence and a keeper of the ruled kind: the wave without end from every held state. -/
theorem the_sentence_at_each_held_state_and_a_keeper_of_the_ruled_kind_give_the_wave_without_end_from_every_held_state
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X)
    (the_sentence : AtEachHeldStateSomeStepWouldTurn pert held d)
    (p : P) (hC : PutsBackUpToUnseen pert held d after p) :
    ∀ x, held x → ∃ t ∈ pert, ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧
        (∃ g, UnseenByPerturbations pert held d g ∧ e j = g x) ∧
        d (e j) = oscillator (d x) (2 * j) ∧ d (t (e j)) = oscillator (d x) (2 * j + 1) := by
  intro x hx
  obtain ⟨t, ht, hturn⟩ := the_sentence x hx
  exact ⟨t, ht,
    where_a_step_would_turn_a_distinction_at_a_held_state_a_keeper_of_the_ruled_kind_gives_the_wave_without_end_from_that_state_on_that_step
      pert held d after p hC t ht x hx hturn⟩

/-- Part 2. The weaker form, some held state, and a keeper of the ruled kind give the builder's conclusion of
25 November word for word. No hinge, no form of a record, no protocol that keeps none. -/
theorem the_form_of_some_held_state_and_a_keeper_of_the_ruled_kind_give_the_builders_wave_without_end_with_no_hinge_and_no_form_of_a_record
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X)
    (some_step_would_turn_it : SomeStepWouldTurn pert held d)
    (p : P) (hC : PutsBackUpToUnseen pert held d after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧
        (∃ g, UnseenByPerturbations pert held d g ∧ e j = g x) ∧
        d (e j) = oscillator (d x) (2 * j) ∧ d (t (e j)) = oscillator (d x) (2 * j + 1) := by
  obtain ⟨t, ht, x, hx, hturn⟩ := some_step_would_turn_it
  exact ⟨t, ht, x, hx,
    where_a_step_would_turn_a_distinction_at_a_held_state_a_keeper_of_the_ruled_kind_gives_the_wave_without_end_from_that_state_on_that_step
      pert held d after p hC t ht x hx hturn⟩

/-- Part 3. Where a distinction's re-entry crosses it and is one of the steps, the sentence holds. -/
theorem where_a_distinctions_re_entry_crosses_it_and_is_one_of_the_steps_the_sentence_holds_at_each_held_state
    {X D : Type*} (steps : Set (X → X)) (held : X → Prop) (reads : D → X → Bool) (re : X → X) (d : D)
    (hc : APFSib.Basement.CrossesAt reads re d) (hre : re ∈ steps) :
    AtEachHeldStateSomeStepWouldTurn steps held (reads d) :=
  fun x _ => ⟨re, hre,
    APFSib.BasementHingeThm.a_step_that_crosses_a_distinction_turns_its_side_over_at_every_state reads re d
      hc x⟩

/-- Part 3. Then with a keeper of the ruled kind the wave runs, from every held state, on the re-entry. -/
theorem where_a_distinctions_re_entry_crosses_it_and_is_one_of_the_steps_a_keeper_of_the_ruled_kind_gives_the_wave_without_end_on_the_re_entry
    {X P D : Type*} (steps : Set (X → X)) (held : X → Prop) (reads : D → X → Bool) (re : X → X) (d : D)
    (hc : APFSib.Basement.CrossesAt reads re d) (hre : re ∈ steps)
    (after : P → (X → X) → X → X) (p : P) (hC : PutsBackUpToUnseen steps held (reads d) after p)
    (x : X) (hx : held x) :
    ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p re (e j) ∧
        (∃ g, UnseenByPerturbations steps held (reads d) g ∧ e j = g x) ∧
        reads d (e j) = oscillator (reads d x) (2 * j) ∧
        reads d (re (e j)) = oscillator (reads d x) (2 * j + 1) :=
  where_a_step_would_turn_a_distinction_at_a_held_state_a_keeper_of_the_ruled_kind_gives_the_wave_without_end_from_that_state_on_that_step
    steps held (reads d) after p hC re hre x hx
    (APFSib.BasementHingeThm.a_step_that_crosses_a_distinction_turns_its_side_over_at_every_state reads re d
      hc x)

/-- Part 4. The sentence gives the hinge at each held state, where what does not draw a distinction leaves
its side as the perturbation put it. -/
theorem the_sentence_gives_the_hinge_at_each_held_state_where_what_does_not_draw_a_distinction_leaves_its_side_as_the_perturbation_put_it
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (hfree : ∀ (q : P) (d : D), ¬ DrawsOne maintained sufficient usesToRealize q d →
      ∀ t x, reads d (after q t x) = reads d (t x))
    (the_sentence : ∀ d : D, AtEachHeldStateSomeStepWouldTurn pert held (reads d)) :
    HoldingIsDrawing pert held reads after maintained sufficient usesToRealize := by
  intro p d x hx hholds
  by_contra hnot
  obtain ⟨t, ht, hturn⟩ := the_sentence d x hx
  exact hturn ((hfree p d hnot t x).symm.trans (hholds t ht))

/-- Part 4. With a protocol that does not draw each distinction, the hinge at each held state and the
sentence are one. -/
theorem where_what_does_not_draw_a_distinction_leaves_its_side_and_some_protocol_does_not_draw_it_the_hinge_at_each_held_state_is_the_sentence
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (hfree : ∀ (q : P) (d : D), ¬ DrawsOne maintained sufficient usesToRealize q d →
      ∀ t x, reads d (after q t x) = reads d (t x))
    (hnone : ∀ d : D, ∃ n : P, ¬ DrawsOne maintained sufficient usesToRealize n d) :
    HoldingIsDrawing pert held reads after maintained sufficient usesToRealize ↔
      ∀ d : D, AtEachHeldStateSomeStepWouldTurn pert held (reads d) := by
  constructor
  · intro hh d x hx
    obtain ⟨n, hn⟩ := hnone d
    by_contra hno
    apply hn
    refine hh n d x hx (fun t ht => ?_)
    rw [hfree n d hn t x]
    by_contra hne
    exact hno ⟨t, ht, hne⟩
  · exact
      the_sentence_gives_the_hinge_at_each_held_state_where_what_does_not_draw_a_distinction_leaves_its_side_as_the_perturbation_put_it
        pert held reads after maintained sufficient usesToRealize hfree

/-- Part 4. So the sentence gives the builder's hinge on all that is held, his one hypothesis not ruled. -/
theorem where_something_is_held_the_sentence_gives_the_builders_hinge_on_all_that_is_held
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (hsome : ∃ x, held x)
    (hfree : ∀ (q : P) (d : D), ¬ DrawsOne maintained sufficient usesToRealize q d →
      ∀ t x, reads d (after q t x) = reads d (t x))
    (the_sentence : ∀ d : D, AtEachHeldStateSomeStepWouldTurn pert held (reads d)) :
    HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient usesToRealize :=
  the_hinge_at_each_held_state_gives_the_hinge_on_all_that_is_held pert held reads after maintained
    sufficient usesToRealize hsome
    (the_sentence_gives_the_hinge_at_each_held_state_where_what_does_not_draw_a_distinction_leaves_its_side_as_the_perturbation_put_it
      pert held reads after maintained sufficient usesToRealize hfree the_sentence)

/-- Part 4. The builder's wave under the ruled reading, with the sentence in place of his hinge. -/
theorem the_builders_wave_under_the_ruled_reading_runs_with_the_sentence_in_place_of_his_hinge
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop)
    (hsome : ∃ x, held x)
    (hfreeAll : ∀ (q : P) (d : D), ¬ DrawsOne maintained sufficient usesToRealize q d →
      ∀ t x, reads d (after q t x) = reads d (t x))
    (the_sentence : ∀ d : D, AtEachHeldStateSomeStepWouldTurn pert held (reads d))
    (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D), DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (d0 : D) (hne : (recordOf d0).Nonempty)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d0 (after n t x) = reads d0 (t x))
    (p : P) (hC : PutsBackUpToUnseen pert held (reads d0) after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧
        (∃ g, UnseenByPerturbations pert held (reads d0) g ∧ e j = g x) ∧
        reads d0 (e j) = oscillator (reads d0 x) (2 * j) ∧
        reads d0 (t (e j)) = oscillator (reads d0 x) (2 * j + 1) :=
  under_the_ruled_reading_the_wave_without_end_from_the_forms_on_file_and_the_hinge_on_all_that_is_held
    pert held reads after maintained sufficient usesToRealize tested
    (where_something_is_held_the_sentence_gives_the_builders_hinge_on_all_that_is_held pert held reads after
      maintained sufficient usesToRealize hsome hfreeAll the_sentence)
    recordOf hone d0 hne hevery n hnone hfree p hC

/-- Part 5, a control. One side, one step that turns it, a keeper that puts it back and keeps no record. The
sentence holds, the keeper is of the ruled kind, and the hinge on all that is held fails. -/
theorem a_keeper_may_put_a_side_back_and_draw_nothing_so_the_sentence_alone_does_not_give_the_hinge :
    AtEachHeldStateSomeStepWouldTurn ({fun b : Bool => !b} : Set (Bool → Bool)) (fun _ => True)
        (fun b : Bool => b) ∧
      PutsBackUpToUnseen ({fun b : Bool => !b} : Set (Bool → Bool)) (fun _ => True) (fun b : Bool => b)
        (fun (q : Bool) (t : Bool → Bool) (x : Bool) => if q then x else t x) true ∧
      ¬ HoldingOnAllThatIsHeldIsDrawing ({fun b : Bool => !b} : Set (Bool → Bool)) (fun _ => True)
        (fun (_ : Unit) (b : Bool) => b)
        (fun (q : Bool) (t : Bool → Bool) (x : Bool) => if q then x else t x)
        (fun _ : Bool => (∅ : Set Unit)) (fun _ _ _ => False) (fun _ _ _ => True) := by
  refine ⟨fun x _ => ⟨fun b => !b, Set.mem_singleton _, by cases x <;> simp⟩, ?_, ?_⟩
  · intro t _ x _
    exact ⟨fun y => y, no_change_is_a_change_the_perturbations_cannot_see _ _ _, by simp⟩
  · intro h
    obtain ⟨sigma, _, hs, _⟩ := h true () (fun t _ x _ => by simp)
    exact hs

/-- Part 6. The sentence and a keeper of the ruled kind, given to the modulator: its two outputs turn a
quarter at each change. -/
theorem the_sentence_and_a_keeper_of_the_ruled_kind_given_to_the_modulator_turn_its_two_outputs_a_quarter_at_each_change
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X)
    (the_sentence : AtEachHeldStateSomeStepWouldTurn pert held d)
    (p : P) (hC : PutsBackUpToUnseen pert held d after p)
    (x0 : X) (h0 : held x0)
    (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep (d x0) s = s) :
    ∃ (e : Nat → X) (τ : Nat → X → X) (a : Nat → Bool), e 0 = x0 ∧
      (∀ j, τ j ∈ pert ∧ e (j + 1) = after p (τ j) (e j) ∧ a (2 * j) = d (τ j (e j)) ∧
        a (2 * j + 1) = d (e (j + 1))) ∧
      ∀ k, drivenTrace eightStep hold a s k 3 = ((quarterOn (3 : Fin 8) 7)^[k] s) 3 ∧
        drivenTrace eightStep hold a s k 7 = ((quarterOn (3 : Fin 8) 7)^[k] s) 7 :=
  where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_the_modulator_turns_a_quarter_each_time
    pert held d (after p) the_sentence
    (a_keeper_that_puts_back_up_to_a_change_the_perturbations_cannot_see_maintains_the_distinction_and_keeps_what_is_held_held
      pert held d after p hC).1
    (a_keeper_that_puts_back_up_to_a_change_the_perturbations_cannot_see_maintains_the_distinction_and_keeps_what_is_held_held
      pert held d after p hC).2
    x0 h0 hold hh s hs

end APFSib.SentenceToRuledWave
