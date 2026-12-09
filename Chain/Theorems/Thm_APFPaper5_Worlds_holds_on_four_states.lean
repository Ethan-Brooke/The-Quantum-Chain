/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_holds_on_four_states
title: Three supplied worlds in which an admitted word acts on four raw states: one where it is a quarter turn and every sentence of the count route holds, one where it draws a reading, one where it merges two states
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
revision_note: "the eight declared forms" (EightHoldOn4, EightHoldOn) means the Lean forms as they stood at
 FOUNDATION_INPUTS revision 2026-10-04.1. B02's added sentence (revision 2026-11-14.1) is proved of each
 four-state world separately, in the proposed form APFB02.B02SourceMeaning_r2.
source: supplied data (Def_APFPaper5_Worlds_FourStateWords, Def_APFPaper5_Worlds_TwoObjects). The conditions
 tested are those of Def_APFB02_HoldOnDistinctions and Def_APFB02_ToldApart.
consumes_inputs: none as hypotheses. Declared forms and named clauses are PROVED of supplied data, which
 certifies nothing about the physical inputs.
statement: for each of the three four-state worlds: the eight declared forms hold; B02 holds as revised; the
 two distinctions tell the four states apart; the one-letter word [true] is admitted somewhere and takes each
 raw state to the stated one, in the sense that the profile after is the profile before read after the word.
 World Q (quarter turn): nothing is drawn, every combination is still held after, the number of oppositions
 between any two states is kept, every state is moved exactly one opposition away, and two steps turn both
 distinctions over. World X (mix): the map is one to one and onto and every combination is still held after,
 but a reading of two distinctions is drawn and a relation changes. World M (merge): nothing is drawn and each
 distinction still takes both sides after, but one combination is no longer held and two different physical
 objects become one. World U (two raw states, from earlier): after its word the distinction is settled, so
 neither condition holds.
reading: with B02 as revised, "nothing is drawn" and "B02 still holds after" are each needed and neither gives
 the other: World X has the second without the first, World M the first without the second. World M also
 shows what the added sentence does: under the first sentence of B02 alone, said after the map, World M would
 pass. World Q shows the four sentences of the count route (the added sentence, told apart, a hold keeps
 every relation, something moves) are consistent with the eight declared forms together, with the hold an
 admitted word.
not_claimed: that any of these worlds is a physical context; that the declared forms say what a word does to a
 state (they do not; the reading of "after" is supplied); independence from the inputs as the author means
 them. A2 and BW hold in these worlds with one admissible configuration.
-/
import Definitions.Def_APFPaper5_Worlds_FourStateWords
import Theorems.Thm_APFB02_hold_rearranges_distinctions
import Theorems.Thm_APFB02_told_apart_consistent

set_option autoImplicit false
namespace APFPaper5.Worlds

/-! Facts that hold whatever the two letters do. -/

theorem word_acts (t s : Fin 4 → Fin 4) (x : Fin 4) (w : List Bool) :
    contOf t s (t x) w ↔ contOf t s x ([true] ++ w) := Iff.rfl

theorem contOf_inj (t s : Fin 4 → Fin 4) (p q : List Bool)
    (hsep : ∀ a b : Fin 4, dA (run4 t s a p) = dA (run4 t s b p) →
      dA (run4 t s a q) = dA (run4 t s b q) → a = b) :
    ∀ a b : Fin 4, contOf t s a = contOf t s b → a = b := by
  intro a b h
  exact hsep a b (Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun h p)))
    (Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun h q)))

theorem four_states_told_apart (Cont : Fin 4 → List Bool → Prop) :
    APFB02.ToldApart Cont (fun (d : Dist4) (x : Fin 4) => d.val x) := by
  intro x y h
  have hA : dA x = dA y := h ⟨dA, Or.inl rfl⟩
  have hB : dB x = dB y := h ⟨dB, Or.inr rfl⟩
  rw [world_C_reads_tell_apart x y hA hB]

theorem four_states_meet_B02_r2 (Cont : Fin 4 → List Bool → Prop) (h8 : EightHoldOn4 Cont) :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => Cont) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  ⟨h8.2.1, fun _ => APFB02.everyCombinationHeld_of_eachTakesBothSides _ world_C_each_alone⟩

theorem four_states_every_combination :
    APFB02.EveryCombinationHeld (fun (d : Dist4) (x : Fin 4) => d.val x) :=
  APFB02.everyCombinationHeld_of_eachTakesBothSides _ world_C_each_alone

/-! World Q: the word is a quarter turn. -/

theorem quarter_reads :
    ∀ x : Fin 4, dA (quarterMap x) = xor false (dB x) ∧ dB (quarterMap x) = xor true (dA x) := by
  decide

theorem world_Q_eight_hold : EightHoldOn4 (contOf quarterMap id) :=
  eight_hold_of_four_objects _
    (contOf_inj quarterMap id [] [true] (by decide))
    (by show dA (run4 quarterMap id 3 [true]) = true; decide)

theorem world_Q_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf quarterMap id) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r2 _ world_Q_eight_hold

theorem world_Q_nothing_drawn :
    APFB02.NothingDrawn (fun (d : Dist4) (x : Fin 4) => d.val x) quarterMap := by
  rintro ⟨d, rfl | rfl⟩
  · exact ⟨⟨dB, Or.inr rfl⟩, false, fun x => (quarter_reads x).1⟩
  · exact ⟨⟨dA, Or.inl rfl⟩, true, fun x => (quarter_reads x).2⟩

theorem world_Q_still_held_after :
    APFB02.StillHeldAfter (fun (d : Dist4) (x : Fin 4) => d.val x) quarterMap :=
  APFB02.still_held_after_of_onto _ _ four_states_every_combination (by decide)

theorem world_Q_keeps_every_relation :
    ∀ x y : Fin 4, opposed4 (quarterMap x) (quarterMap y) = opposed4 x y := by
  decide

theorem world_Q_moves_one_away : ∀ x : Fin 4, opposed4 x (quarterMap x) = 1 := by
  decide

theorem world_Q_two_steps_turn_both_over :
    ∀ x : Fin 4, dA (quarterMap (quarterMap x)) = !(dA x) ∧
      dB (quarterMap (quarterMap x)) = !(dB x) ∧ quarterMap (quarterMap x) ≠ x := by
  decide

theorem world_Q_all_together :
    EightHoldOn4 (contOf quarterMap id) ∧
    APFB02.EveryCombinationHeld (fun (d : Dist4) (x : Fin 4) => d.val x) ∧
    APFB02.ToldApart (contOf quarterMap id) (fun (d : Dist4) (x : Fin 4) => d.val x) ∧
    (∀ (x : Fin 4) (w : List Bool),
      contOf quarterMap id (quarterMap x) w ↔ contOf quarterMap id x ([true] ++ w)) ∧
    (∀ x y : Fin 4, opposed4 (quarterMap x) (quarterMap y) = opposed4 x y) ∧
    (∀ x : Fin 4, opposed4 x (quarterMap x) = 1) ∧
    (∀ x : Fin 4, quarterMap (quarterMap x) ≠ x) :=
  ⟨world_Q_eight_hold, four_states_every_combination, four_states_told_apart _,
    word_acts quarterMap id, world_Q_keeps_every_relation, world_Q_moves_one_away,
    fun x => (world_Q_two_steps_turn_both_over x).2.2⟩

/-! World X: the word draws a reading of the two distinctions. -/

theorem mix_reads : ∀ x : Fin 4, dA (mixMap x) = dA x ∧ dB (mixMap x) = xor (dA x) (dB x) := by
  decide

theorem world_X_eight_hold : EightHoldOn4 (contOf mixMap swapMap) :=
  eight_hold_of_four_objects _
    (contOf_inj mixMap swapMap [] [false] (by decide))
    (by show dA (run4 mixMap swapMap 3 [true]) = true; decide)

theorem world_X_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf mixMap swapMap) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r2 _ world_X_eight_hold

theorem world_X_one_to_one_and_onto : Function.Bijective mixMap := by
  constructor
  · intro a b
    revert a b
    decide
  · intro y
    revert y
    decide

theorem world_X_still_held_after :
    APFB02.StillHeldAfter (fun (d : Dist4) (x : Fin 4) => d.val x) mixMap :=
  APFB02.still_held_after_of_onto _ _ four_states_every_combination world_X_one_to_one_and_onto.2

theorem world_X_draws_a_reading :
    ¬ APFB02.NothingDrawn (fun (d : Dist4) (x : Fin 4) => d.val x) mixMap := by
  intro h
  obtain ⟨⟨e, he⟩, b, hb⟩ := h ⟨dB, Or.inr rfl⟩
  have key : ∀ b : Bool, (¬ ∀ x : Fin 4, dB (mixMap x) = xor b (dA x)) ∧
      (¬ ∀ x : Fin 4, dB (mixMap x) = xor b (dB x)) := by decide
  rcases he with rfl | rfl
  · exact (key b).1 hb
  · exact (key b).2 hb

theorem world_X_changes_a_relation : opposed4 (mixMap 0) (mixMap 1) ≠ opposed4 0 1 := by
  decide

/-! World M: the word merges two raw states. -/

theorem merge_reads :
    ∀ x : Fin 4, dA (mergeMap x) = xor false (dA x) ∧ dB (mergeMap x) = xor false (dA x) := by
  decide

theorem world_M_eight_hold : EightHoldOn4 (contOf mergeMap swapMap) :=
  eight_hold_of_four_objects _
    (contOf_inj mergeMap swapMap [] [false] (by decide))
    (by show dA (run4 mergeMap swapMap 3 [true]) = true; decide)

theorem world_M_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf mergeMap swapMap) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r2 _ world_M_eight_hold

theorem world_M_nothing_drawn :
    APFB02.NothingDrawn (fun (d : Dist4) (x : Fin 4) => d.val x) mergeMap := by
  rintro ⟨d, rfl | rfl⟩
  · exact ⟨⟨dA, Or.inl rfl⟩, false, fun x => (merge_reads x).1⟩
  · exact ⟨⟨dA, Or.inl rfl⟩, false, fun x => (merge_reads x).2⟩

theorem world_M_each_still_takes_both_sides :
    (∃ x y : Fin 4, dA (mergeMap x) ≠ dA (mergeMap y)) ∧
      ∃ x y : Fin 4, dB (mergeMap x) ≠ dB (mergeMap y) := by
  decide

theorem world_M_not_still_held_after :
    ¬ APFB02.StillHeldAfter (fun (d : Dist4) (x : Fin 4) => d.val x) mergeMap := by
  intro h
  obtain ⟨x, hx⟩ := h {⟨dA, Or.inl rfl⟩, ⟨dB, Or.inr rfl⟩} (fun e => e.val 1)
  have h1 : dA (mergeMap x) = dA 1 := hx ⟨dA, Or.inl rfl⟩ (Finset.mem_insert_self _ _)
  have h2 : dB (mergeMap x) = dB 1 :=
    hx ⟨dB, Or.inr rfl⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have key : ∀ x : Fin 4, dA (mergeMap x) = dA 1 → dB (mergeMap x) = dB 1 → False := by decide
  exact key x h1 h2

theorem world_M_two_objects_become_one :
    mergeMap 0 = mergeMap 2 ∧ contOf mergeMap swapMap 0 ≠ contOf mergeMap swapMap 2 := by
  refine ⟨by decide, fun h => ?_⟩
  have h02 := contOf_inj mergeMap swapMap [] [false] (by decide) 0 2 h
  exact absurd h02 (by decide)

/-! World U, from Def_APFPaper5_Worlds_TwoObjects: its word settles the one distinction. -/

theorem world_U_not_still_held_after :
    ¬ APFB02.StillHeldAfter (fun (d : Dist) (x : Bool) => d.val x) (fun x => afterU x [true]) := by
  intro h
  obtain ⟨x, hx⟩ := h {⟨id, rfl⟩} (fun _ => false)
  have h1 : id (afterU x [true]) = false := hx ⟨id, rfl⟩ (Finset.mem_singleton_self _)
  have key : ∀ x : Bool, id (afterU x [true]) = false → False := by decide
  exact key x h1

theorem world_U_draws :
    ¬ APFB02.NothingDrawn (fun (d : Dist) (x : Bool) => d.val x) (fun x => afterU x [true]) := by
  intro h
  obtain ⟨⟨e, he⟩, b, hb⟩ := h ⟨id, rfl⟩
  have key : ∀ b : Bool, ¬ ∀ x : Bool, id (afterU x [true]) = xor b (id x) := by decide
  subst he
  exact key b hb

end APFPaper5.Worlds
