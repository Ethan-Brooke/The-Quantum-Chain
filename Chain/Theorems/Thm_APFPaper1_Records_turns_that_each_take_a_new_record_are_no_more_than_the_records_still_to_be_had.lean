/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper1_Records_turns_that_each_take_a_new_record_are_no_more_than_the_records_still_to_be_had
title: Where what is kept only grows and each record is counted once, the record a turn adds is not one already kept, and turns that each take a new record are no more than the records gained; under a cap, no more than the records still to be had
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-26, 05:15 Pacific time ("Yes"), as this seat's record
 RULING_the_three_ways_of_booking_stand_as_the_authors_reading_of_B06_2026-11-26 has it; it is a named
 reading and not an input. The third note of session EthanBrooke-01WrrBvt of 2026-11-25, section 5, which
 asks how many records k turns of one recorded side take and leaves it to this seat as a matter of
 typing. FOUNDATION_INPUTS at revision 2026-11-20.2, B06, for the two sentences read: "each distinction
 has one record" and that a process pays for each record it keeps. FOUNDATION_INPUTS is not consumed: no
 declared form is used.
consumes_inputs: none.
named_hypotheses: that what is kept only grows along the run (hgrow); that each of the first n steps adds
 at least one record (hturn), which is how "a step that changes what is recorded books its own floor" is
 typed here; a cap on the number of records kept (hcap). All three are hypotheses of the theorems. None
 is derived.
statement: (the_record_a_turn_adds_is_not_one_already_kept) a record kept at the start is kept at every
 step, so a record new at a step is another record.
 (turns_that_each_take_a_new_record_are_no_more_than_the_records_gained) the number kept at the start
 plus the number of such steps is at most the number kept at the end.
 (under_a_cap_such_turns_are_no_more_than_the_records_still_to_be_had).
reading: one distinction has one record, kept once however often its side is turned. If each turn of a
 recorded side books its own floor, the floor is the record of something else. So such turns are bounded
 by the records still to be had, not by the number of marks drawn.
not_claimed: that a turn of a recorded side takes a new record (it is the hypothesis); that the cap is
 what B04 says; that records only grow (it is the hypothesis; the pull-back seat has a theorem of that
 kind on its own definitions, not used here); anything about turns that keep no record; that any input
 is derived.
-/
import Mathlib.Data.Finset.Card

set_option autoImplicit false
namespace APFPaper1.Records

theorem the_record_a_turn_adds_is_not_one_already_kept {R : Type*} (K : Nat → Finset R)
    (hgrow : ∀ i, K i ⊆ K (i + 1)) (r0 : R) (h0 : r0 ∈ K 0) (i : Nat) (r : R)
    (hnew : r ∉ K i) : r0 ∈ K i ∧ r ≠ r0 := by
  have hall : ∀ j, r0 ∈ K j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => exact hgrow j ih
  refine ⟨hall i, fun h => ?_⟩
  rw [h] at hnew
  exact hnew (hall i)

theorem turns_that_each_take_a_new_record_are_no_more_than_the_records_gained {R : Type*}
    (K : Nat → Finset R) (n : Nat) (hturn : ∀ i, i < n → K i ⊂ K (i + 1)) :
    (K 0).card + n ≤ (K n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => hturn i (by omega))
    have h2 := Finset.card_lt_card (hturn n (by omega))
    omega

theorem under_a_cap_such_turns_are_no_more_than_the_records_still_to_be_had {R : Type*}
    (K : Nat → Finset R) (n cap : Nat) (hturn : ∀ i, i < n → K i ⊂ K (i + 1))
    (hcap : (K n).card ≤ cap) : n ≤ cap - (K 0).card := by
  have h := turns_that_each_take_a_new_record_are_no_more_than_the_records_gained K n hturn
  omega

end APFPaper1.Records
