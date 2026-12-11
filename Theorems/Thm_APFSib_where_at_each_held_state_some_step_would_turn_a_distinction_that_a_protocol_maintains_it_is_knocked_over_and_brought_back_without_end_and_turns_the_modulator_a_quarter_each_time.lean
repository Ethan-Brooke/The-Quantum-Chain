/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_it_is_knocked_over_and_brought_back_without_end_and_turns_the_modulator_a_quarter_each_time
title: Stages 1 to 3 of the plan of 12:03 today, as one typed line
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. The sentence. At each held state some step of the context would turn the distinction. This
 is the author's reading of "enforceable" (records 86 to 89), said of each held state. What it gives, with two
 things beside it: a protocol maintains the distinction against those steps, and what is held is still held
 after the protocol's answer. Then from any held state the distinction is knocked over and brought back without
 end: its side runs as the wave of the mark. And given to Spencer-Brown's modulator, it turns the two outputs a
 quarter at each change. Whose theorems. The wave and the quarter turn are the builder's, of 25 November (pass
 187). His hypotheses are about records: some protocol keeps no record and changes no side, and holding the
 distinction at each held state takes a record. Here they are shown to give the sentence, and the sentence is
 shown to be all his two theorems use of them. Two controls. The builder's once-only world meets this seat's
 form of 09:42 today, which asked for some held state only, and does not meet the sentence. And where no step
 moves any state and something is held, the sentence fails. Not derived here: the sentence, the maintaining
 protocol, that the modulator is what reads the side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AtEachHeldStateSomeStepWouldTurnTheDistinction
import Definitions.Def_APFSib_SomeStepWouldTurnADistinctionAndEveryDistinctionIsOneThatSomeStepWouldTurn
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input

set_option autoImplicit false

namespace APFSib.Enforceable

open LawsOfForm APFPaper1.Enforce APFPaper5.K1

/-- The sentence at each held state gives this seat's form of 09:42, where something is held. -/
theorem the_sentence_at_each_held_state_gives_the_form_of_some_held_state_where_something_is_held
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (h : AtEachHeldStateSomeStepWouldTurn steps held d) (something_is_held : ∃ x, held x) :
    SomeStepWouldTurn steps held d := by
  obtain ⟨x, hx⟩ := something_is_held
  obtain ⟨t, ht, hd⟩ := h x hx
  exact ⟨t, ht, x, hx, hd⟩

/-- The builder's hypotheses of 25 November give the sentence: where some protocol keeps no record and
changes no side, and holding the distinction at each held state takes a record, at each held state some
perturbation would turn it. -/
theorem the_builders_hypotheses_on_records_give_the_sentence_at_each_held_state
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (keeps : P → Prop) (n : P) (hn : ¬ keeps n)
    (hfree : ∀ t x, d (after n t x) = d (t x))
    (hat : ∀ x, held x → ∀ p, (∀ t ∈ pert, d (after p t x) = d x) → keeps p) :
    AtEachHeldStateSomeStepWouldTurn pert held d := by
  intro x hx
  obtain ⟨t, ht, hd⟩ :=
    where_holding_at_a_state_takes_a_record_some_perturbation_takes_it_to_the_other_end pert d after
      keeps n hn hfree x (hat x hx)
  refine ⟨t, ht, ?_⟩
  rw [hd]
  cases d x <;> simp

/-- The sentence, a protocol that maintains the distinction, and what is held staying held: the
distinction is knocked over and brought back without end, and its side is the wave. -/
theorem where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_it_is_knocked_over_and_brought_back_without_end
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (answer : (X → X) → X → X)
    (the_sentence : AtEachHeldStateSomeStepWouldTurn steps held d)
    (the_protocol_maintains_it : MaintainsAgainst steps held d answer)
    (what_is_held_stays_held : ∀ t ∈ steps, ∀ x, held x → held (answer t x))
    (x0 : X) (h0 : held x0) :
    ∃ (e : Nat → X) (τ : Nat → X → X), e 0 = x0 ∧
      ∀ j, held (e j) ∧ τ j ∈ steps ∧ e (j + 1) = answer (τ j) (e j) ∧
        d (e j) = oscillator (d x0) (2 * j) ∧ d (τ j (e j)) = oscillator (d x0) (2 * j + 1) := by
  have hat : ∀ x, held x → ∀ q : Bool,
      (∀ t ∈ steps, d ((fun (q : Bool) (t : X → X) (x : X) => if q then answer t x else t x) q t x) = d x) →
        q = true := by
    intro x hx q hq
    cases q with
    | true => rfl
    | false =>
      obtain ⟨t, ht, hd⟩ := the_sentence x hx
      exact absurd (hq t ht) hd
  exact the_two_ends_of_a_drawn_distinction_make_the_wave_without_end steps held d
    (fun (q : Bool) (t : X → X) (x : X) => if q then answer t x else t x) (fun q => q = true) false
    (by simp) (fun _ _ => rfl) hat true the_protocol_maintains_it what_is_held_stays_held x0 h0

/-- And given to Spencer-Brown's modulator, it turns the two outputs a quarter at each change. -/
theorem where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_the_modulator_turns_a_quarter_each_time
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (answer : (X → X) → X → X)
    (the_sentence : AtEachHeldStateSomeStepWouldTurn steps held d)
    (the_protocol_maintains_it : MaintainsAgainst steps held d answer)
    (what_is_held_stays_held : ∀ t ∈ steps, ∀ x, held x → held (answer t x))
    (x0 : X) (h0 : held x0)
    (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep (d x0) s = s) :
    ∃ (e : Nat → X) (τ : Nat → X → X) (a : Nat → Bool), e 0 = x0 ∧
      (∀ j, τ j ∈ steps ∧ e (j + 1) = answer (τ j) (e j) ∧ a (2 * j) = d (τ j (e j)) ∧
        a (2 * j + 1) = d (e (j + 1))) ∧
      ∀ k, drivenTrace eightStep hold a s k 3 = ((quarterOn (3 : Fin 8) 7)^[k] s) 3 ∧
        drivenTrace eightStep hold a s k 7 = ((quarterOn (3 : Fin 8) 7)^[k] s) 7 := by
  have hat : ∀ x, held x → ∀ q : Bool,
      (∀ t ∈ steps, d ((fun (q : Bool) (t : X → X) (x : X) => if q then answer t x else t x) q t x) = d x) →
        q = true := by
    intro x hx q hq
    cases q with
    | true => rfl
    | false =>
      obtain ⟨t, ht, hd⟩ := the_sentence x hx
      exact absurd (hq t ht) hd
  exact a_drawn_distinction_knocked_over_and_brought_back_without_end_turns_the_modulator_a_quarter_each_time
    steps held d (fun (q : Bool) (t : X → X) (x : X) => if q then answer t x else t x)
    (fun q => q = true) false (by simp) (fun _ _ => rfl) hat true the_protocol_maintains_it
    what_is_held_stays_held x0 h0 hold hh s hs

/-- A control. The builder's once-only world meets the form of some held state and does not meet the
sentence at each held state. -/
theorem the_once_only_world_meets_the_form_of_some_held_state_and_not_the_sentence_at_each_held_state :
    SomeStepWouldTurn OnceOnly.pert (fun _ => True) (fun z : OnceOnly.St => z.1) ∧
    ¬ AtEachHeldStateSomeStepWouldTurn OnceOnly.pert (fun _ => True) (fun z : OnceOnly.St => z.1) := by
  constructor
  · exact ⟨fun z => (xor z.1 z.2, z.2), rfl, (false, true), trivial, by simp⟩
  · intro h
    obtain ⟨t, ht, hd⟩ := h (false, false) trivial
    have e : t = fun z : OnceOnly.St => (xor z.1 z.2, z.2) := ht
    subst e
    simp at hd

/-- A control. Where no step moves any state and something is held, the sentence fails. -/
theorem where_no_step_moves_any_state_and_something_is_held_the_sentence_at_each_held_state_fails
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (no_step_moves : ∀ t ∈ steps, ∀ x, t x = x) (something_is_held : ∃ x, held x) :
    ¬ AtEachHeldStateSomeStepWouldTurn steps held d := by
  intro h
  obtain ⟨x, hx⟩ := something_is_held
  obtain ⟨t, ht, hd⟩ := h x hx
  exact hd (by rw [no_step_moves t ht x])

end APFSib.Enforceable
