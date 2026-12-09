/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper5_K1_on_Spencer_Browns_ring_the_knock_is_the_one_held_state_the_circuit_reaches_once_its_input_is_crossed_and_it_takes_four_steps_from_every_held_state
title: On Spencer-Brown's ring, the knock is the one held state the circuit reaches once its input is crossed, and
 it takes four steps from every held state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 12:42 Pacific: "sib working, proceed", to this
 seat's offer to take K1 and K2 next. Record 117: the chain reads Spencer-Brown's ring directly. K1's ring as
 typed (Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee): a side and eight marks; held, the ring
 settled on the side; knock, the side turned over and the ring run four steps. Call 19 (record 115): held is
 settled. Imported: row 415 (a held ring knocked is held) and the K1 file of the wave (a settled ring stays
 while its input stays).
status: PROVED, of K1's ring as typed, with no hypothesis but the data of each statement.
statement: in words.
 1. Running the ring k steps and then j more is running it k plus j steps.
 2. From a held state, with the input crossed, any held ring the circuit reaches is the knock's ring: the knock
    is the one held state the circuit reaches once its input is crossed.
 3. The knock crosses the input, is held, and the ring run four or more steps from a held state with the input
    crossed is the knock's ring.
 4. Three steps are not enough from any held state: four is the fewest that settle every one.
note: What it shows. K1's knock is not a free choice once a knock is the input crossed and the ring left to
 settle. Its four steps are the fewest that settle every held state, and any more give the same. K1's held is
 call 19 typed: the ring's step leaves it as it is. K1's state is the state of Spencer-Brown's circuit: its
 input and its eight crosses, the domain of eightStep. That the knock is the input crossed is the reading of
 the modulator as driven by its input; this seat's theorem of 26 November shows the knock of the world of marks
 is that. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input

set_option autoImplicit false

namespace APFPaper5.K1.TheKnockForced

open LawsOfForm
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. Running the ring k steps and then j more is running it k plus j steps.** -/
theorem running_the_ring_k_steps_and_then_j_more_is_running_it_k_plus_j_steps {n : Nat}
    (step : Bool → (Fin n → Bool) → Fin n → Bool) (a : Bool) (k j : Nat) (s : Fin n → Bool) :
    settle step a (k + j) s = settle step a j (settle step a k s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show step a (settle step a (k + j) s) = step a (settle step a j (settle step a k s))
    rw [ih]

/-- **2. From a held state with the input crossed, any held ring the circuit reaches is the knock's.** -/
theorem from_a_held_state_with_the_input_crossed_any_held_ring_the_circuit_reaches_is_the_knocks
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) (k : Nat)
    (hk : eightStep (!z.1) (settle eightStep (!z.1) k z.2) = settle eightStep (!z.1) k z.2) :
    ((!z.1), settle eightStep (!z.1) k z.2) = knock z := by
  have h4 : eightStep (!z.1) (settle eightStep (!z.1) 4 z.2) = settle eightStep (!z.1) 4 z.2 :=
    (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
  have e1 : settle eightStep (!z.1) (k + 4) z.2 = settle eightStep (!z.1) k z.2 := by
    rw [running_the_ring_k_steps_and_then_j_more_is_running_it_k_plus_j_steps]
    exact APFPaper5.K1.while_the_input_stays_a_settled_ring_stays eightStep _ _ hk 4
  have e2 : settle eightStep (!z.1) (4 + k) z.2 = settle eightStep (!z.1) 4 z.2 := by
    rw [running_the_ring_k_steps_and_then_j_more_is_running_it_k_plus_j_steps]
    exact APFPaper5.K1.while_the_input_stays_a_settled_ring_stays eightStep _ _ h4 k
  show ((!z.1), settle eightStep (!z.1) k z.2) = ((!z.1), settle eightStep (!z.1) 4 z.2)
  rw [← e1, ← e2, Nat.add_comm]

/-- **3. The knock crosses the input, is held, and four or more steps give its ring.** -/
theorem the_knock_crosses_the_input_is_held_and_four_or_more_steps_give_its_ring
    (z : APFPaper5.K1.SideAndRing.St) (hz : held z) :
    (knock z).1 = !z.1 ∧ held (knock z) ∧ ∀ k, 4 ≤ k → settle eightStep (!z.1) k z.2 = (knock z).2 := by
  have h4 := (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
  refine ⟨rfl, h4, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [running_the_ring_k_steps_and_then_j_more_is_running_it_k_plus_j_steps]
  exact APFPaper5.K1.while_the_input_stays_a_settled_ring_stays eightStep _ _ h4 j

/-- **4. Three steps are not enough from any held state.** -/
theorem three_steps_are_not_enough_from_any_held_state (z : APFPaper5.K1.SideAndRing.St) (hz : held z) :
    settle eightStep (!z.1) 3 z.2 ≠ (knock z).2 := by
  obtain ⟨a, s⟩ := z
  have hs : eightStep a s = s := hz
  rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

end APFPaper5.K1.TheKnockForced
