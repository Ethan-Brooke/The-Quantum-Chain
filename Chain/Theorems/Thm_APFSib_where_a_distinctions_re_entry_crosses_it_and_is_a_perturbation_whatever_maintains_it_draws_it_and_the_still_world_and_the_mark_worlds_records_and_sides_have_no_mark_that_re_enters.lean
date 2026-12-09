/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_where_a_distinctions_re_entry_crosses_it_and_is_a_perturbation_whatever_maintains_it_draws_it_and_the_still_world_and_the_mark_worlds_records_and_sides_have_no_mark_that_re_enters
title: Where a distinction's re-entry crosses it and is a perturbation, whatever maintains it draws it. In the
 still world, and on the mark world's records and sides, nothing reads as a mark that re-enters
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 11:01 Pacific: "* every occupant is the same - these are all the same
 thing, so if one has it they all have it.  the grids held distinctions are indeed forms of the mark.  This may
 end up as the input that brings spencer brown into the spine?" His words are NOT recorded here as a ruling and
 nothing is installed. FOUNDATION_INPUTS at 2026-11-28.1, block basement_20261126, whose last sentence is "Where
 the occupant keeps no record of a mark drawn round its own cell, that mark's re-entry crosses it, and keeps no
 record of any distinction the occupant does record." The basement's typed terms of 2026-11-26 (APFSib.Basement:
 ReEnters, HeldOn, HeldIsAMarkThatReEnters, CrossesAt). The builder's pass 184 of 2026-11-25 (APFPaper1.Enforce:
 MaintainsAgainst and his theorems on it) and his form of the hinge of pass 190
 (HoldingOnAllThatIsHeldIsDrawing). This seat's row 279. The builder's still world and the mark world of Paper 6,
 with his theorem that a round of the three axes keeps which sides are open.
status: PROVED, from the files named. Neither the author's sentence nor the basement's is typed here as a form of
 an input, and no form is proposed. Theorems 2 to 5 are the builder's pass 184 said with the basement's crossing
 as the perturbation; they add no idea to his. Every world named is SUPPLIED.
statement: in words.
 1. (a_step_that_crosses_a_distinction_turns_its_side_over_at_every_state) A step that crosses a distinction
    turns its side over at every state.
 2. (where_a_distinctions_re_entry_crosses_it_and_is_a_perturbation_whatever_maintains_it_keeps_its_record) Let
    the re-entry of a distinction cross it and be one of the perturbations, let some state be held, and let
    whatever keeps no record of it change no side of it. Then whatever maintains it keeps its record. No protocol
    that keeps no record is asked for.
 3. (where_each_unrecorded_distinctions_re_entry_crosses_it_and_is_a_perturbation_the_hinge_holds_on_what_is_unrecorded)
    The same in the terms of the source data, for a set of distinctions: where each one's re-entry crosses it and
    is a perturbation, a protocol that maintains one of them on all that is held draws it.
 4. (where_no_perturbation_turns_a_distinction_over_and_some_protocol_does_not_draw_it_the_hinge_on_all_that_is_held_fails)
    The limit. Where no perturbation turns a distinction over at a held state, and some protocol does not draw it
    and changes no side of it, the hinge on all that is held fails.
 5. (where_the_re_entries_are_all_the_perturbations_and_change_nothing_else_the_hinge_on_all_that_is_held_fails_at_a_distinction_outside_them)
    So where the perturbations are only the re-entries of a set of distinctions, and each changes no side of a
    distinction outside the set, the hinge on all that is held fails at any distinction outside the set that
    some protocol does not draw and changes no side of.
 6. (a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters) A reading that the step
    never takes from drawn to undrawn is at no state a mark that re-enters.
 7. (where_no_step_undraws_a_reading_the_ruling_of_11_26_holds_of_it_only_where_no_state_is_held) So of such a
    reading the typed ruling of 2026-11-26 holds exactly where no state is held.
 8. (in_the_still_world_along_a_step_its_words_carry_out_no_reading_is_a_mark_that_re_enters,
    in_the_still_world_with_a_step_its_words_carry_out_the_typed_ruling_holds_only_where_the_records_allow_no_state)
    In the still world, along a step its words carry out, no reading of the state is a mark that re-enters; and
    the typed ruling holds of a distinction exactly where the kept records allow no state.
 9. (in_the_mark_world_along_a_step_its_words_carry_out_no_record_reads_as_a_mark_that_re_enters) In the mark
    world, along a step its words carry out, no record reads as a mark that re-enters.
 10. (in_the_mark_world_no_reading_of_whether_a_side_is_open_is_a_mark_that_re_enters_along_the_turn) In the mark
    world, along the turn to the next axis, no reading of whether a side is open is a mark that re-enters, at any
    number: a mark that re-enters reads the other way after three steps, and a round of the three axes reads as
    before.
note: Theorems 8 to 10 say nothing of the grid half of the one world; that is not run here. Whether the grid's
 distinctions that an occupant leaves unrecorded are the readings of 9 and 10 or something else is not typed. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing
import Theorems.Thm_APFPaper1_Enforce_a_distinction_that_no_free_protocol_maintains_is_turned_over_by_some_perturbation_and_what_maintains_it_moves
import Theorems.Thm_APFSib_the_still_world_against_the_basements_last_sentence_as_installed_no_word_of_it_crosses_any_reading_and_on_the_records_the_mark_world_is_no_different
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place

set_option autoImplicit false

namespace APFSib.BasementHingeThm

section TheJoin

open LawsOfForm APFSib.Basement APFPaper1.Enforce

/-- A step that crosses a distinction turns its side over at every state. -/
theorem a_step_that_crosses_a_distinction_turns_its_side_over_at_every_state {X D : Type*}
    (reads : D → X → Bool) (re : X → X) (d : D) (hc : CrossesAt reads re d) (x : X) :
    reads d (re x) ≠ reads d x := by
  intro e
  have h := hc x
  rw [e] at h
  cases hb : reads d x
  · rw [hb] at h
    exact Bool.noConfusion h
  · rw [hb] at h
    exact Bool.noConfusion h

/-- **Where a distinction's re-entry crosses it and is a perturbation, whatever maintains it keeps its
record.** The builder's pass 184, said with the crossing as the perturbation. -/
theorem where_a_distinctions_re_entry_crosses_it_and_is_a_perturbation_whatever_maintains_it_keeps_its_record
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X)
    (keeps : P → Prop) (re : X → X) (hre : re ∈ pert) (hc : ∀ x, d (re x) = !d x) (x0 : X) (hx0 : held x0)
    (hfreeAll : ∀ q, ¬ keeps q → ∀ t x, d (after q t x) = d (t x)) :
    ∀ p, MaintainsAgainst pert held d (after p) → keeps p := by
  intro p hp
  by_contra hk
  have h1 : d (after p re x0) = d x0 := hp re hre x0 hx0
  rw [hfreeAll p hk re x0, hc x0] at h1
  cases hb : d x0
  · rw [hb] at h1
    exact Bool.noConfusion h1
  · rw [hb] at h1
    exact Bool.noConfusion h1

/-- **Where each unrecorded distinction's re-entry crosses it and is a perturbation, the hinge holds on what
is unrecorded.** -/
theorem where_each_unrecorded_distinctions_re_entry_crosses_it_and_is_a_perturbation_the_hinge_holds_on_what_is_unrecorded
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (unrec : Set D) (re : D → X → X) (hpert : ∀ d ∈ unrec, re d ∈ pert)
    (hcross : ∀ d ∈ unrec, CrossesAt reads (re d) d) (x0 : X) (hx0 : held x0)
    (hfree : ∀ p d, ¬ DrawsOne maintained sufficient usesToRealize p d →
      ∀ t x, reads d (after p t x) = reads d (t x)) :
    ∀ p, ∀ d ∈ unrec, MaintainsAgainst pert held (reads d) (after p) →
      DrawsOne maintained sufficient usesToRealize p d := by
  intro p d hd hp
  exact where_a_distinctions_re_entry_crosses_it_and_is_a_perturbation_whatever_maintains_it_keeps_its_record
    pert held (reads d) after (fun q => DrawsOne maintained sufficient usesToRealize q d) (re d)
    (hpert d hd) (hcross d hd) x0 hx0 (fun q hq => hfree q d hq) p hp

/-- **The limit.** Where no perturbation turns a distinction over at a held state, and some protocol does not
draw it and changes no side of it, the hinge on all that is held fails. -/
theorem where_no_perturbation_turns_a_distinction_over_and_some_protocol_does_not_draw_it_the_hinge_on_all_that_is_held_fails
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (d : D) (n : P) (hn : ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d (after n t x) = reads d (t x))
    (hnone : ∀ t ∈ pert, ∀ x, held x → reads d (t x) = reads d x) :
    ¬ HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient usesToRealize := by
  intro h
  exact hn (h n d
    (where_nothing_turns_a_side_over_what_keeps_no_record_maintains_it pert held (reads d) after n hfree
      hnone))

/-- **Where the re-entries are all the perturbations and change nothing else, the hinge on all that is held
fails at a distinction outside them.** -/
theorem where_the_re_entries_are_all_the_perturbations_and_change_nothing_else_the_hinge_on_all_that_is_held_fails_at_a_distinction_outside_them
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (unrec : Set D) (re : D → X → X) (hall : ∀ t ∈ pert, ∃ d ∈ unrec, t = re d)
    (hkeep : ∀ d ∈ unrec, ∀ e, e ∉ unrec → ∀ x, reads e (re d x) = reads e x)
    (e : D) (he : e ∉ unrec) (n : P) (hn : ¬ DrawsOne maintained sufficient usesToRealize n e)
    (hfree : ∀ t x, reads e (after n t x) = reads e (t x)) :
    ¬ HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient usesToRealize := by
  refine where_no_perturbation_turns_a_distinction_over_and_some_protocol_does_not_draw_it_the_hinge_on_all_that_is_held_fails
    pert held reads after maintained sufficient usesToRealize e n hn hfree ?_
  intro t ht x _
  obtain ⟨d, hd, rfl⟩ := hall t ht
  exact hkeep d hd e he x

end TheJoin

section WhatReEnters

open LawsOfForm APFSib.Basement APFSib.StillBasementThm

/-- **A reading that no step takes from drawn to undrawn is nowhere a mark that re-enters.** -/
theorem a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters {X : Type*}
    (d : X → Bool) (re : X → X) (hmono : ∀ x, d x = true → d (re x) = true) (x : X) :
    ¬ ReEnters (fun t => d (re^[t] x)) := by
  intro h
  have h0 : d (re x) = value (Form.cross (normal (d x))) := h 0
  have h1 : d (re (re x)) = value (Form.cross (normal (d (re x)))) := h 1
  rw [the_crossing_read_by_the_basements_value_turns_a_value_over] at h0 h1
  cases hb : d x
  · rw [hb] at h0
    have h0' : d (re x) = true := h0
    have h2 := hmono (re x) h0'
    rw [h0', h2] at h1
    exact Bool.noConfusion h1
  · rw [hb] at h0
    have h2 := hmono x hb
    rw [h2] at h0
    exact Bool.noConfusion h0

/-- **Of such a reading the typed ruling of 2026-11-26 holds exactly where no state is held.** -/
theorem where_no_step_undraws_a_reading_the_ruling_of_11_26_holds_of_it_only_where_no_state_is_held
    {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (re : X → X) (d : D)
    (hmono : ∀ x, reads d x = true → reads d (re x) = true) :
    HeldIsAMarkThatReEnters reads allows K re d ↔ ∀ x, ¬ HeldOn allows K re x := by
  constructor
  · intro h x hx
    exact a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters (reads d) re
      hmono x (h x hx)
  · intro h x hx
    exact absurd hx (h x)

end WhatReEnters

section TheStillWorld

open APFPaper1.Continuation APFSib.Basement APFOne.StillWorld

/-- **In the still world, along a step its words carry out, no reading is a mark that re-enters.** -/
theorem in_the_still_world_along_a_step_its_words_carry_out_no_reading_is_a_mark_that_re_enters
    (r : St → Bool) (re : St → St)
    (hw : ∀ x : St, ∃ (g h : Fin 3) (W : Word Fr g h), Executes step W x (re x)) (x : St) :
    ¬ ReEnters (fun t => r (re^[t] x)) := by
  refine a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters r re ?_ x
  intro y hy
  obtain ⟨g, h, W, hex⟩ := hw y
  rw [no_word_moves_any_raw_state W y (re y) hex]
  exact hy

/-- **In the still world, with a step its words carry out, the typed ruling holds of a distinction exactly
where the kept records allow no state.** -/
theorem in_the_still_world_with_a_step_its_words_carry_out_the_typed_ruling_holds_only_where_the_records_allow_no_state
    {D Rec : Type*} (reads : D → St → Bool) (allows : Rec → St → Prop) (K : Finset Rec) (re : St → St)
    (hw : ∀ x : St, ∃ (g h : Fin 3) (W : Word Fr g h), Executes step W x (re x)) (d : D) :
    HeldIsAMarkThatReEnters reads allows K re d ↔
      ∀ x : St, x ∉ APFPaper1.RecordOccupant.allowed allows K := by
  have hid : ∀ y : St, re y = y := by
    intro y
    obtain ⟨g, h, W, hex⟩ := hw y
    exact no_word_moves_any_raw_state W y (re y) hex
  constructor
  · intro h x hx
    have hheld : HeldOn allows K re x := by
      intro t
      rw [Function.iterate_fixed (hid x) t]
      exact hx
    exact in_the_still_world_along_a_step_its_words_carry_out_no_reading_is_a_mark_that_re_enters (reads d) re
      hw x (h x hheld)
  · intro h x hx
    exact absurd (hx 0) (h x)

end TheStillWorld

section TheMarkWorld

open APFPaper1.Continuation APFSib.Basement APFSib.StillBasementThm APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- **In the mark world, along a step its words carry out, no record reads as a mark that re-enters.** -/
theorem in_the_mark_world_along_a_step_its_words_carry_out_no_record_reads_as_a_mark_that_re_enters
    (rc : Rc) (re : St → St)
    (hw : ∀ x : St, ∃ (g h : Fin 3) (W : Word Fr g h), Executes step W x (re x)) (x : St) :
    ¬ ReEnters (fun t => (re^[t] x).1 rc) := by
  refine a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters
    (fun y : St => y.1 rc) re ?_ x
  intro y hy
  obtain ⟨g, h, W, hex⟩ := hw y
  exact in_the_mark_world_no_word_undraws_a_record W y (re y) hex rc hy

/-- **In the mark world, along the turn, no reading of whether a side is open is a mark that re-enters.** A
mark that re-enters reads the other way after three steps; a round of the three axes reads as before. -/
theorem in_the_mark_world_no_reading_of_whether_a_side_is_open_is_a_mark_that_re_enters_along_the_turn
    (s : Bool) (d : Num4 → Bool) (hd : ∀ q, d q = true ↔ SideOpen s q) (q : Num4) :
    ¬ ReEnters (fun t => d (relay^[t] q)) := by
  intro h
  have h0 : d (relay q) = LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal (d q))) := h 0
  have h1 : d (relay (relay q)) =
      LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal (d (relay q)))) := h 1
  have h2 : d (relay (relay (relay q))) =
      LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal (d (relay (relay q))))) := h 2
  rw [the_crossing_read_by_the_basements_value_turns_a_value_over] at h0 h1 h2
  have hround : d (relay (relay (relay q))) = d q := by
    have e := a_round_of_the_three_axes_keeps_which_sides_are_open s q
    cases hb : d q
    · cases hc : d (relay (relay (relay q)))
      · rfl
      · exact absurd ((hd q).mpr (e.mp ((hd _).mp hc))) (by rw [hb]; exact Bool.noConfusion)
    · exact (hd _).mpr (e.mpr ((hd q).mp hb))
  rw [h1, h0] at h2
  rw [hround] at h2
  cases hb : d q
  · rw [hb] at h2
    exact Bool.noConfusion h2
  · rw [hb] at h2
    exact Bool.noConfusion h2

end TheMarkWorld

end APFSib.BasementHingeThm
