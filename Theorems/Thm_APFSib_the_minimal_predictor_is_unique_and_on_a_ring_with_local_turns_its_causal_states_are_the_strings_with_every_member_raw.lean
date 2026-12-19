/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_the_minimal_predictor_is_unique_and_on_a_ring_with_local_turns_its_causal_states_are_the_strings_with_every_member_raw
title: The minimal predictor is unique, and on a ring with local turns its causal states are the strings, with every
 member raw
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 18:12 ("Yes", to the scope). The 27 November ring file (the author,
 2026-11-27 05:03 Pacific), whose lemma a_turn_at_a_member_keeps_every_string_and_the_loop is used.
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words.
 The machine in general.
 1. (the_causal_run_is_the_run_of_the_class) Running the causal states is running the machine, up to one future.
 2. (the_causal_machine_predicts) From the causal state of a state, the causal machine reads along every list of
    steps what the machine reads.
 3. (a_predictor_identifies_only_states_with_one_future) Any predictor identifies two states only when they have
    one future.
 4. (a_predictor_maps_onto_the_causal_states) Any predictor's states map onto the causal states, each image of a
    state going to that state's causal state.
 5. (no_predictor_has_fewer_states_than_there_are_causal_states) So no predictor with finitely many states has
    fewer states than there are causal states. With 2, the causal machine is the least predictor.
 6. (a_predictor_of_the_least_size_identifies_exactly_the_states_of_one_future) A predictor with no more states
    than there are causal states identifies two states exactly when they have one future: the least predictor is
    unique up to naming its states.
 7. (where_every_step_keeps_the_reading_one_future_is_one_reading) Where every step keeps the reading, one future
    is one reading now.
 8. (where_every_step_keeps_the_reading_there_are_as_many_causal_states_as_readings) and, where every reading
    occurs, there are exactly as many causal states as readings.
 The 27 November ring (odd and even), its local turns the steps, its three strings the reading.
 9. (on_the_ring_one_future_is_one_set_of_strings) Two states have one future exactly when their strings agree.
 10. (on_the_ring_there_are_eight_causal_states) There are eight causal states.
 11. (on_the_ring_every_causal_state_leaves_every_member_raw) Every causal state holds states with either side at
    any member.
 12. (on_the_ring_the_loop_is_read_off_the_causal_state) The loop is the same across a causal state.
 The ring of quarter turns, its quarter turns the steps, its three strings the reading.
 13. (a_quarter_turn_advances_its_member_one_count_and_no_other)
 14. (a_quarter_turn_keeps_every_string_and_the_loop)
 15. (on_the_quarter_turn_ring_one_future_is_one_set_of_strings)
 16. (on_the_quarter_turn_ring_there_are_sixty_four_causal_states)
 17. (on_the_quarter_turn_ring_every_causal_state_leaves_every_member_raw) every causal state holds states with
    every one of the four counts at any member.
 18. (on_the_quarter_turn_ring_the_loop_is_read_off_the_causal_state) the loop is the three strings added.
note: What it shows. Prediction, taken as B01 with P1 (a state is its future; states with one future are one),
 has a least machine, and it is unique (1 to 6). On a ring whose steps are local turns and whose readings are kept
 by every turn, the least predictor's states are exactly the readings (7, 8). With the strings as the reading,
 its states are the strings: eight on the 27 November ring, sixty-four with quarter turns, and no member's side is
 part of any causal state (9 to 18). This is the gauge statement in the language of prediction: the predictor
 sees only what every local turn keeps.
 What it does not show. That the strings are the only reading the world allows on the ring: that is supplied here
 (a reading that a turn changes, a side, would make the sides part of the causal states, as 7 says). That the
 causal states are exactly the orbits of the turns (likely, not typed). That the quarter-turn ring is the chain's:
 its orientation and its counting in four are this seat's lift of the 27 November ring. The computed causal states
 of the E4 ring (search/) are not typed. Nothing on probability, dynamics or a group beyond counting in two or four.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings
import Theorems.Thm_APFB06_on_a_ring_with_a_turn_at_each_member_no_record_that_every_turn_keeps_can_give_a_member_a_side_the_loop_is_held_with_every_member_raw_and_an_odd_loop_leaves_no_section
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.Predictor

variable {S A O : Type}

/-- 1. Running the causal states is running the machine, up to one future. -/
theorem the_causal_run_is_the_run_of_the_class (step : A → S → S) (read : S → O) (w : List A) (x : S) :
    run (causalStep step read) w (Quotient.mk (futureSetoid step read) x) =
      Quotient.mk (futureSetoid step read) (run step w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (step a x)

/-- 2. The causal machine predicts the machine. -/
theorem the_causal_machine_predicts (step : A → S → S) (read : S → O) :
    Predicts step read (causalStep step read) (causalRead step read)
      (Quotient.mk (futureSetoid step read)) := by
  intro w x
  rw [the_causal_run_is_the_run_of_the_class]
  rfl

/-- 3. Any predictor identifies two states only when they have one future. -/
theorem a_predictor_identifies_only_states_with_one_future (step : A → S → S) (read : S → O) {S' : Type}
    (step' : A → S' → S') (read' : S' → O) (f : S → S') (hf : Predicts step read step' read' f)
    (x y : S) (hxy : f x = f y) : SameFuture step read x y := by
  intro w
  rw [← hf w x, ← hf w y, hxy]

/-- 4. Any predictor's states map onto the causal states. -/
theorem a_predictor_maps_onto_the_causal_states [Nonempty S] (step : A → S → S) (read : S → O) {S' : Type}
    (step' : A → S' → S') (read' : S' → O) (f : S → S') (hf : Predicts step read step' read' f) :
    ∃ g : S' → CausalState step read, Function.Surjective g ∧
      ∀ x, g (f x) = Quotient.mk (futureSetoid step read) x := by
  classical
  have key : ∀ x, (if h : ∃ x', f x' = f x then Quotient.mk (futureSetoid step read) h.choose
      else Quotient.mk (futureSetoid step read) (Classical.arbitrary S)) =
      Quotient.mk (futureSetoid step read) x := by
    intro x
    have h : ∃ x', f x' = f x := ⟨x, rfl⟩
    rw [dif_pos h]
    exact Quotient.sound
      (a_predictor_identifies_only_states_with_one_future step read step' read' f hf _ _ h.choose_spec)
  refine ⟨fun y => if h : ∃ x, f x = y then Quotient.mk (futureSetoid step read) h.choose
      else Quotient.mk (futureSetoid step read) (Classical.arbitrary S), ?_, key⟩
  intro c
  induction c using Quotient.inductionOn with
  | h x => exact ⟨f x, key x⟩

/-- 5. No predictor with finitely many states has fewer states than there are causal states. -/
theorem no_predictor_has_fewer_states_than_there_are_causal_states [Nonempty S] (step : A → S → S)
    (read : S → O) {S' : Type} [Finite S'] (step' : A → S' → S') (read' : S' → O) (f : S → S')
    (hf : Predicts step read step' read' f) :
    Nat.card (CausalState step read) ≤ Nat.card S' := by
  obtain ⟨g, hg, -⟩ := a_predictor_maps_onto_the_causal_states step read step' read' f hf
  exact Nat.card_le_card_of_surjective g hg

/-- 6. A predictor with no more states than there are causal states identifies two states exactly when they have
one future. -/
theorem a_predictor_of_the_least_size_identifies_exactly_the_states_of_one_future [Nonempty S]
    (step : A → S → S) (read : S → O) {S' : Type} [Finite S'] (step' : A → S' → S') (read' : S' → O)
    (f : S → S') (hf : Predicts step read step' read' f)
    (hsize : Nat.card S' ≤ Nat.card (CausalState step read)) (x y : S) :
    f x = f y ↔ SameFuture step read x y := by
  obtain ⟨g, hg, hgf⟩ := a_predictor_maps_onto_the_causal_states step read step' read' f hf
  have hbij := hg.bijective_of_nat_card_le hsize
  constructor
  · exact a_predictor_identifies_only_states_with_one_future step read step' read' f hf x y
  · intro hxy
    apply hbij.1
    rw [hgf, hgf]
    exact Quotient.sound hxy

theorem a_run_keeps_a_reading_every_step_keeps (step : A → S → S) (read : S → O)
    (hkeep : ∀ a x, read (step a x) = read x) (w : List A) (x : S) : read (run step w x) = read x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (ih (step a x)).trans (hkeep a x)

/-- 7. Where every step keeps the reading, one future is one reading now. -/
theorem where_every_step_keeps_the_reading_one_future_is_one_reading (step : A → S → S) (read : S → O)
    (hkeep : ∀ a x, read (step a x) = read x) (x y : S) : SameFuture step read x y ↔ read x = read y := by
  constructor
  · intro h
    exact h []
  · intro h w
    rw [a_run_keeps_a_reading_every_step_keeps step read hkeep,
      a_run_keeps_a_reading_every_step_keeps step read hkeep, h]

/-- 8. Where every step keeps the reading and every reading occurs, there are as many causal states as
readings. -/
theorem where_every_step_keeps_the_reading_there_are_as_many_causal_states_as_readings (step : A → S → S)
    (read : S → O) (hkeep : ∀ a x, read (step a x) = read x) (hsurj : Function.Surjective read) :
    Nat.card (CausalState step read) = Nat.card O := by
  have hinj : Function.Injective (causalRead step read) := by
    intro c d hcd
    induction c using Quotient.inductionOn with
    | h x =>
      induction d using Quotient.inductionOn with
      | h y =>
        exact Quotient.sound
          ((where_every_step_keeps_the_reading_one_future_is_one_reading step read hkeep x y).2 hcd)
  have hon : Function.Surjective (causalRead step read) := by
    intro o
    obtain ⟨x, hx⟩ := hsurj o
    exact ⟨Quotient.mk (futureSetoid step read) x, hx⟩
  exact Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hon⟩)

end APFSib.Predictor

namespace APFSib.OddEvenRing

open APFSib.Predictor APFB06.ByTheTie.Ring

theorem on_the_ring_every_turn_keeps_the_strings (i : Fin 3) (x : GS) :
    ringStrings (localTurn i x) = ringStrings x :=
  funext fun k => (a_turn_at_a_member_keeps_every_string_and_the_loop i k x).1

/-- 9. On the 27 November ring, two states have one future exactly when their strings agree. -/
theorem on_the_ring_one_future_is_one_set_of_strings (x y : GS) :
    SameFuture localTurn ringStrings x y ↔ ringStrings x = ringStrings y :=
  where_every_step_keeps_the_reading_one_future_is_one_reading localTurn ringStrings
    on_the_ring_every_turn_keeps_the_strings x y

/-- 10. On the 27 November ring there are eight causal states. -/
theorem on_the_ring_there_are_eight_causal_states :
    Nat.card (CausalState localTurn ringStrings) = 8 := by
  have hsurj : Function.Surjective ringStrings := by
    intro t
    refine ⟨(fun _ => false, t), funext fun k => ?_⟩
    simp [ringStrings, string]
  rw [where_every_step_keeps_the_reading_there_are_as_many_causal_states_as_readings localTurn ringStrings
    on_the_ring_every_turn_keeps_the_strings hsurj]
  simp [Nat.card_eq_fintype_card]

/-- 11. Every causal state of the 27 November ring holds states with either side at any member. -/
theorem on_the_ring_every_causal_state_leaves_every_member_raw (x : GS) (i : Fin 3) (b : Bool) :
    ∃ y, SameFuture localTurn ringStrings x y ∧ y.1 i = b := by
  by_cases h : x.1 i = b
  · exact ⟨x, fun _ => rfl, h⟩
  · refine ⟨localTurn i x, ?_, ?_⟩
    · exact (on_the_ring_one_future_is_one_set_of_strings x (localTurn i x)).2
        (on_the_ring_every_turn_keeps_the_strings i x).symm
    · have e := (a_turn_at_a_member_turns_that_member_over_and_no_other i x).1
      simp only [memberSide] at e
      rw [e]
      cases hb : x.1 i <;> cases b <;> simp_all

/-- 12. On the 27 November ring the loop is the same across a causal state. -/
theorem on_the_ring_the_loop_is_read_off_the_causal_state (x y : GS)
    (h : SameFuture localTurn ringStrings x y) : loop x = loop y := by
  have hs := (on_the_ring_one_future_is_one_set_of_strings x y).1 h
  rw [← the_three_strings_add_up_to_the_loop x, ← the_three_strings_add_up_to_the_loop y]
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  have h2 := congrFun hs 2
  simp only [ringStrings] at h0 h1 h2
  rw [h0, h1, h2]

end APFSib.OddEvenRing

namespace APFSib.QuarterTurnRing

open APFSib.Predictor

/-- 13. A quarter turn advances its member one count and no other. -/
theorem a_quarter_turn_advances_its_member_one_count_and_no_other (i : Fin 3) (x : QS) :
    (quarterTurn i x).1 i = x.1 i + 1 ∧ ∀ j : Fin 3, j ≠ i → (quarterTurn i x).1 j = x.1 j := by
  refine ⟨by simp [quarterTurn], fun j hj => by simp [quarterTurn, hj]⟩

/-- 14. A quarter turn keeps every string and the loop. -/
theorem a_quarter_turn_keeps_every_string_and_the_loop (i k : Fin 3) (x : QS) :
    qstring k (quarterTurn i x) = qstring k x ∧ qloop (quarterTurn i x) = qloop x := by
  obtain ⟨s, l⟩ := x
  constructor
  · fin_cases i <;> fin_cases k <;> simp [qstring, quarterTurn] <;> ring
  · fin_cases i <;> simp [qloop, quarterTurn] <;> ring

theorem a_quarter_turn_keeps_the_strings (i : Fin 3) (x : QS) : qstrings (quarterTurn i x) = qstrings x :=
  funext fun k => (a_quarter_turn_keeps_every_string_and_the_loop i k x).1

/-- 15. On the quarter-turn ring, two states have one future exactly when their strings agree. -/
theorem on_the_quarter_turn_ring_one_future_is_one_set_of_strings (x y : QS) :
    SameFuture quarterTurn qstrings x y ↔ qstrings x = qstrings y :=
  where_every_step_keeps_the_reading_one_future_is_one_reading quarterTurn qstrings
    a_quarter_turn_keeps_the_strings x y

/-- 16. On the quarter-turn ring there are sixty-four causal states. -/
theorem on_the_quarter_turn_ring_there_are_sixty_four_causal_states :
    Nat.card (CausalState quarterTurn qstrings) = 64 := by
  have hsurj : Function.Surjective qstrings := by
    intro t
    refine ⟨(fun _ => 0, t), funext fun k => ?_⟩
    simp [qstrings, qstring]
  rw [where_every_step_keeps_the_reading_there_are_as_many_causal_states_as_readings quarterTurn qstrings
    a_quarter_turn_keeps_the_strings hsurj]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem a_run_of_quarter_turns_at_one_member_advances_it_by_their_number (i : Fin 3) (n : ℕ) (x : QS) :
    (run quarterTurn (List.replicate n i) x).1 i = x.1 i + n := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ]
    show (run quarterTurn (List.replicate n i) (quarterTurn i x)).1 i = _
    rw [ih, (a_quarter_turn_advances_its_member_one_count_and_no_other i x).1]
    push_cast
    ring

/-- 17. Every causal state of the quarter-turn ring holds states with every count at any member. -/
theorem on_the_quarter_turn_ring_every_causal_state_leaves_every_member_raw (x : QS) (i : Fin 3)
    (v : ZMod 4) : ∃ y, SameFuture quarterTurn qstrings x y ∧ y.1 i = v := by
  refine ⟨run quarterTurn (List.replicate (v - x.1 i).val i) x, ?_, ?_⟩
  · exact (on_the_quarter_turn_ring_one_future_is_one_set_of_strings _ _).2
      (a_run_keeps_a_reading_every_step_keeps quarterTurn qstrings a_quarter_turn_keeps_the_strings _ x).symm
  · rw [a_run_of_quarter_turns_at_one_member_advances_it_by_their_number, ZMod.natCast_zmod_val]
    ring

/-- 18. On the quarter-turn ring the loop is the three strings added, so it is the same across a causal
state. -/
theorem on_the_quarter_turn_ring_the_loop_is_read_off_the_causal_state (x y : QS)
    (h : SameFuture quarterTurn qstrings x y) :
    qloop x = qstring 0 x + qstring 1 x + qstring 2 x ∧ qloop x = qloop y := by
  have hloop : ∀ z : QS, qloop z = qstring 0 z + qstring 1 z + qstring 2 z := by
    intro z
    have e1 : ((0 : Fin 3) + 1) = 1 := by decide
    have e2 : ((1 : Fin 3) + 1) = 2 := by decide
    have e3 : ((2 : Fin 3) + 1) = 0 := by decide
    simp only [qloop, qstring, e1, e2, e3]
    ring
  refine ⟨hloop x, ?_⟩
  have hs := (on_the_quarter_turn_ring_one_future_is_one_set_of_strings x y).1 h
  rw [hloop x, hloop y]
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  have h2 := congrFun hs 2
  simp only [qstrings] at h0 h1 h2
  rw [h0, h1, h2]

end APFSib.QuarterTurnRing
