/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFMark_a_one_to_one_step_of_a_finite_world_comes_back_a_finite_recorder_cannot_keep_every_record_for_ever_and_the_recorder_that_reuses_two_records_goes_by_the_count_in_fours
title: A one-to-one step of a finite world comes back to every state; with finitely many records no recorder keeps every record and changes at every recording for ever; and the recorder that reuses two records is one to one and goes by the count in fours
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:43 Pacific time: "lets cnsult gauage and quantum form to fix what is
 broken before we move on". A direction. No ruling.
 Quantum form, as consulted: a step of a closed system is one to one. In this seat's own files of
 2026-11-20 that is typed for the grid worlds: a word that keeps no record is one to one. The codebank,
 apf/core.py, check_L_irr (this seat's local copy): "Note: c CAN be removed GLOBALLY (the state {s,e} is
 admissible)."
consumes_inputs: none. Statements 1 and 2 are of any finite set. Statements 3 and 4 are of the SUPPLIED
 recorder of pass 213.
statement: in words.
 1. A one-to-one step of a finite world comes back to every state after some number of steps.
 2. With finitely many records, no recorder keeps every record and changes what is recorded at every
    recording for ever. So a tally in a finite world stops, or unmakes a record, or draws on records from
    outside.
 3. The recorder that reuses two records is one to one.
 4. Its two records after n recorded knocks are its two records after the remainder of n by four.
what this shows: the recorder of pass 213 that comes back after four is what statement 1 says any
 one-to-one finite recorder does. It is not a fault of that recorder. The tally of pass 213 never comes
 back because its supply of records has no end; by statement 2 no finite supply would do.
what this does NOT say: that the knock of the worlds of arrangements is one to one (off the settled
 states it is not shown to be); that any world has an endless supply of records; where an arrow comes from.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass214_a_finite_closed_world_output.txt.
-/
import Theorems.Thm_APFMark_the_modulator_with_a_recorder_a_tally_bills_each_recorded_knock_and_never_comes_back_one_that_reuses_two_records_comes_back_after_four_and_no_local_step_undoes_a_recorded_knock
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

namespace APFMark.Words

/-- A one-to-one step of a finite world comes back to every state. -/
theorem a_one_to_one_step_of_a_finite_world_comes_back_to_every_state {α : Type} [Finite α]
    (f : α → α) (hf : Function.Injective f) (x : α) : ∃ k, 0 < k ∧ f^[k] x = x := by
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : Nat => f^[n] x)
  have key : ∀ a b : Nat, a < b → f^[a] x = f^[b] x → ∃ k, 0 < k ∧ f^[k] x = x := by
    intro a b hab e
    refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have e2 : f^[a] (f^[b - a] x) = f^[a] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hab)]
      exact e.symm
    exact (hf.iterate a) e2
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · exact key m n hlt h
  · exact key n m hgt h.symm

/-- With finitely many records, no recorder keeps every record and changes what is recorded at every
recording for ever. -/
theorem with_finitely_many_records_no_recorder_keeps_every_record_and_changes_at_every_recording_for_ever
    {ρ : Type} [Fintype ρ] (c : Nat → Finset ρ) (hkeep : ∀ n, c n ⊆ c (n + 1))
    (hchg : ∀ n, c (n + 1) ≠ c n) : False := by
  have h :=
    records_never_unmade_and_changed_at_every_recording_grow_by_one_at_least_each_time c hkeep hchg
      (Fintype.card ρ + 1)
  have h2 := Finset.card_le_univ (c (Fintype.card ρ + 1))
  omega

/-- The recorder that reuses two records is one to one. -/
theorem the_recorder_that_reuses_two_records_is_one_to_one : Function.Injective countUp := by
  intro a b
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-- Four counts of the recorder that reuses two records change nothing. -/
theorem four_counts_of_the_recorder_that_reuses_two_records_change_nothing :
    countUp^[4] = id := by
  funext c
  exact (every_count_changes_the_two_records_and_four_counts_come_round c).2.2.2

/-- The two records after n recorded knocks are the two records after the remainder of n by four. -/
theorem the_recorder_that_reuses_two_records_goes_by_the_count_in_fours (n : Nat) (c : Bool × Bool) :
    countUp^[n] c = countUp^[n % 4] c := by
  have e : n = n % 4 + 4 * (n / 4) := (Nat.mod_add_div n 4).symm
  have e2 : countUp^[n % 4 + 4 * (n / 4)] c = countUp^[n % 4] c := by
    rw [Function.iterate_add_apply, Function.iterate_mul,
      four_counts_of_the_recorder_that_reuses_two_records_change_nothing, Function.iterate_id]
    rfl
  calc countUp^[n] c = countUp^[n % 4 + 4 * (n / 4)] c := by rw [← e]
    _ = countUp^[n % 4] c := e2

end APFMark.Words
