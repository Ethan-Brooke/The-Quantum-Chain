/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-12, pass 647; not gated, not reviewed)
name: APFOccupant_on_whole_held_states_of_two_rings_the_heading_turn_is_one_step_fixed_by_its_outputs_a_hold_as_K2_types_it_that_respects_the_common_knock_and_carries_each_rings_side_across
title: On whole held states of two rings, the heading turn is one step fixed by its outputs: a hold as K2 types it,
 that respects the common knock and carries each ring's side across
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-12 23:10 Pacific: "Proceed", on MSG builder 367's next step: pass 647,
 the step on whole held states, for Auditor 150's binding condition on R 177 under record 193 (C1, a hold of a
 context). Pass 646 typed C1's check on the outputs only. Built on K1's ring (side and eight marks; held; knock),
 the master's "a settled state and its input are fixed by its two outputs" and "a held ring knocked is held, its
 outputs a quarter turned".
status: PROVED (standard axioms).
statement: A state of two rings is a pair of K1 states (side and eight marks). H picks, for each pair of outputs,
 a held state with those outputs; T is the heading turn on whole states built from H: ring A goes to the held state
 whose outputs are ring B's turned over, ring B to the held state whose outputs are ring A's. (1) Such an H exists.
 (2) A held state is fixed by its two outputs. (3) T is a hold as K2 types it, on the four outputs, against the
 table that is c on the diagonal. (4) T sends every pair to a held pair. (5) On held pairs T respects the common
 knock: knocking both rings after the turn is the turn after knocking both. (6) On held pairs, any held pair whose
 outputs are the heading turn of the pair's outputs is T of the pair: the step on whole held states is fixed by
 the step on outputs. (7) Four turns bring a held pair back, so the turn's reverse is three turns, itself of the
 same kind. (8) On held pairs T carries each ring's side across: A's new side is B's, B's new side is A's.
note: With pass 646 this binds the heading turn to whole held states: the step on outputs that R 177 keeps lifts
 to exactly one step on held pairs, and that step respects the common knock on the whole states, not only on
 their outputs. It does not show the heading turn is the occupant's own re-entry, and it derives nothing from E4:
 record 193 adopted C1, not derived it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_Hold
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.WholeHeldTurn

open APFPaper5.K2
open APFPaper5.K1.SideAndRing (St held knock)

/-- **1.** For each pair of outputs there is a held state with those outputs. -/
theorem a_held_state_for_each_pair_of_outputs :
    ∃ H : Bool → Bool → St, ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b := by
  refine ⟨fun a b => if a = b then (true, if a then ![false, true, false, true, false, false, false, true]
      else ![false, false, true, false, false, true, true, false])
    else (false, if a then ![true, false, false, true, false, false, true, false]
      else ![false, false, true, false, true, false, false, true]), ?_⟩
  intro a b
  cases a <;> cases b <;> (unfold held; decide)

/-- **2.** A held state is fixed by its two outputs. -/
theorem a_held_state_is_fixed_by_its_two_outputs (z w : St) (hz : held z) (hw : held w)
    (h3 : z.2 3 = w.2 3) (h7 : z.2 7 = w.2 7) : z = w := by
  obtain ⟨a, s⟩ := z
  obtain ⟨a', s'⟩ := w
  obtain ⟨ha, hs⟩ :=
    APFPaper5.K1.SettledByTwoOutputs.a_settled_state_and_its_input_are_fixed_by_its_two_outputs a a' s s' hz hw h3 h7
  rw [ha, hs]

/-- **3.** The heading turn on whole states is a hold as K2 types it, on the four outputs. -/
theorem the_whole_state_turn_is_a_hold_as_typed (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : St × St → St × St)
    (hT : ∀ x, T x = (H (!x.2.2 3) (!x.2.2 7), H (x.1.2 3) (x.1.2 7))) (c : ℝ) :
    IsHold (fun (d : Fin 4) (x : St × St) => (![x.1.2 3, x.1.2 7, x.2.2 3, x.2.2 7] : Fin 4 → Bool) d) id
      (fun a b => if a = b then c else 0) T (Equiv.swap 0 2 * Equiv.swap 1 3) ![true, true, false, false] := by
  have h3 : ∀ a b, (H a b).2 3 = a := fun a b => (hH a b).2.1
  have h7 : ∀ a b, (H a b).2 7 = b := fun a b => (hH a b).2.2
  refine ⟨fun i x => ?_, fun a b => ?_⟩
  · fin_cases i <;> simp [hT, h3, h7, Equiv.swap_apply_def]
  · by_cases h : a = b
    · simp [h]
    · simp [h]

/-- **4.** The turn sends every pair to a held pair. -/
theorem the_whole_state_turn_lands_on_held_pairs (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : St × St → St × St)
    (hT : ∀ x, T x = (H (!x.2.2 3) (!x.2.2 7), H (x.1.2 3) (x.1.2 7))) (x : St × St) :
    held (T x).1 ∧ held (T x).2 := by
  rw [hT]
  exact ⟨(hH _ _).1, (hH _ _).1⟩

/-- **5.** On held pairs the turn respects the common knock, on the whole states. -/
theorem the_whole_state_turn_respects_the_common_knock (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : St × St → St × St)
    (hT : ∀ x, T x = (H (!x.2.2 3) (!x.2.2 7), H (x.1.2 3) (x.1.2 7))) (x : St × St)
    (hA : held x.1) (hB : held x.2) :
    (knock (T x).1, knock (T x).2) = T (knock x.1, knock x.2) := by
  have q := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
  obtain ⟨-, kA3, kA7⟩ := q x.1 hA
  obtain ⟨-, kB3, kB7⟩ := q x.2 hB
  obtain ⟨u1, u3, u7⟩ := hH (!x.2.2 3) (!x.2.2 7)
  obtain ⟨v1, v3, v7⟩ := hH (x.1.2 3) (x.1.2 7)
  obtain ⟨ku1, ku3, ku7⟩ := q _ u1
  obtain ⟨kv1, kv3, kv7⟩ := q _ v1
  rw [hT, hT]
  refine Prod.ext ?_ ?_
  · obtain ⟨w1, w3, w7⟩ := hH (!(knock x.2).2 3) (!(knock x.2).2 7)
    exact a_held_state_is_fixed_by_its_two_outputs _ _ ku1 w1
      (by rw [ku3, u7, w3, kB3]) (by rw [ku7, u3, w7, kB7])
  · obtain ⟨w1, w3, w7⟩ := hH ((knock x.1).2 3) ((knock x.1).2 7)
    exact a_held_state_is_fixed_by_its_two_outputs _ _ kv1 w1
      (by rw [kv3, v7, w3, kA3]) (by rw [kv7, v3, w7, kA7])

/-- **6.** On held pairs the step on whole states is fixed by the step on outputs: a held pair whose outputs
are the heading turn of x's outputs is T x. -/
theorem the_whole_state_turn_is_fixed_by_the_turn_on_outputs (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : St × St → St × St)
    (hT : ∀ x, T x = (H (!x.2.2 3) (!x.2.2 7), H (x.1.2 3) (x.1.2 7))) (x y : St × St)
    (hyA : held y.1) (hyB : held y.2) (h0 : y.1.2 3 = !x.2.2 3) (h1 : y.1.2 7 = !x.2.2 7)
    (h2 : y.2.2 3 = x.1.2 3) (h3 : y.2.2 7 = x.1.2 7) : y = T x := by
  rw [hT]
  obtain ⟨u1, u3, u7⟩ := hH (!x.2.2 3) (!x.2.2 7)
  obtain ⟨v1, v3, v7⟩ := hH (x.1.2 3) (x.1.2 7)
  exact Prod.ext (a_held_state_is_fixed_by_its_two_outputs _ _ hyA u1 (by rw [h0, u3]) (by rw [h1, u7]))
    (a_held_state_is_fixed_by_its_two_outputs _ _ hyB v1 (by rw [h2, v3]) (by rw [h3, v7]))

/-- **7.** Four turns bring a held pair back; the turn's reverse is three turns. -/
theorem four_whole_state_turns_bring_a_held_pair_back (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : St × St → St × St)
    (hT : ∀ x, T x = (H (!x.2.2 3) (!x.2.2 7), H (x.1.2 3) (x.1.2 7))) (x : St × St)
    (hA : held x.1) (hB : held x.2) : T (T (T (T x))) = x := by
  have h3 : ∀ a b, (H a b).2 3 = a := fun a b => (hH a b).2.1
  have h7 : ∀ a b, (H a b).2 7 = b := fun a b => (hH a b).2.2
  rw [hT, hT, hT, hT]
  simp only [h3, h7, Bool.not_not]
  exact Prod.ext (a_held_state_is_fixed_by_its_two_outputs _ _ (hH _ _).1 hA (h3 _ _) (h7 _ _))
    (a_held_state_is_fixed_by_its_two_outputs _ _ (hH _ _).1 hB (h3 _ _) (h7 _ _))

/-- **8.** On held pairs the turn carries each ring's side across: A's new side is B's, B's new side is A's. -/
theorem the_whole_state_turn_carries_each_rings_side_across (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : St × St → St × St)
    (hT : ∀ x, T x = (H (!x.2.2 3) (!x.2.2 7), H (x.1.2 3) (x.1.2 7))) (x : St × St)
    (hA : held x.1) (hB : held x.2) : (T x).1.1 = x.2.1 ∧ (T x).2.1 = x.1.1 := by
  have side : ∀ z : St, held z → (z.1 = true ↔ z.2 3 = z.2 7) := by
    intro z hz
    obtain ⟨a, s⟩ := z
    rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hz with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  obtain ⟨u1, u3, u7⟩ := hH (!x.2.2 3) (!x.2.2 7)
  obtain ⟨v1, v3, v7⟩ := hH (x.1.2 3) (x.1.2 7)
  have sA := side _ hA
  have sB := side _ hB
  have su := side _ u1
  have sv := side _ v1
  rw [u3, u7] at su
  rw [v3, v7] at sv
  rw [hT]
  constructor
  · cases h1 : (H (!x.2.2 3) (!x.2.2 7)).1 <;> cases h2 : x.2.1 <;> simp_all
  · cases h1 : (H (x.1.2 3) (x.1.2 7)).1 <;> cases h2 : x.1.1 <;> simp_all

end APFOccupant.WholeHeldTurn
