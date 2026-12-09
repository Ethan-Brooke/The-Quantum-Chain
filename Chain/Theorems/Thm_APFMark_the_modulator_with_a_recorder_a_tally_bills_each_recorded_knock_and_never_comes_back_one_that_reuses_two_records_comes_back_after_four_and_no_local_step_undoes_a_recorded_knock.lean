/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFMark_the_modulator_with_a_recorder_a_tally_bills_each_recorded_knock_and_never_comes_back_one_that_reuses_two_records_comes_back_after_four_and_no_local_step_undoes_a_recorded_knock
title: The modulator with a recorder: a tally keeps one record more for each recorded knock and never comes back; a recorder that reuses two records records every knock and comes back after four; and no run of local steps makes or undoes a recorded knock
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:09 Pacific time: "yes, pull in as much as is practiical on this",
 in answer to this seat's question "Shall I start on step 1?". A direction. No ruling. Target T1 of THE ONE
 PLAN, and Sib's addendum of 15:01 on booking.
 The author's ruling of 2026-11-26 on the three ways of booking: "Holding is booked once."; "A step that
 changes what is recorded books its own floor, and so does its reverse."; "A step that keeps no record is
 free."
 The codebank, apf/core.py, check_L_irr (this seat's local copy, sha256
 71011ab3156057304c8a98b92edfd184678bf7f3ca06fe0baed91a22dfa6b111): "Note: c CAN be removed GLOBALLY (the
 state {s,e} is admissible)."
 The modulator, its knock and what can follow it are those of the world in word form (passes 211 and 212).
consumes_inputs: none. The two recorders are SUPPLIED test data. That the tally takes a record not yet kept
 is built into it, and that the other recorder reuses its records is built into it. The clause on use is
 met by fiat in every mark world on file, the word-form world among them. A2's formal fidelity is NOT
 CERTIFIED and A2 is not used here.
statement: in words.
 1. For any records at all: if no recording unmakes a record and every recording changes what is recorded,
    then after n recordings at least n records more are kept, and no two stages are alike. Taking a record
    not yet kept is not assumed; it follows.
 2. The tally: a step of the modulator alone leaves every record both keep. A recorded knock keeps one
    record more and unmakes none. A run keeps one record more for each recorded knock in it, whatever steps
    of the modulator alone come between, and a run with a recorded knock in it never comes back.
 3. With the ring settled, four recorded knocks bring the modulator back to a state that the same words can
    follow, with four records more kept, and the whole does not come back.
 4. The recorder that reuses two records: every recorded knock changes what is recorded, one, two and three
    recorded knocks leave the records other than they were, and one of its counts unmakes a record. With
    the ring settled, four recorded knocks bring back both what can follow the modulator and the two
    records. Two records serve any number of knocks.
 5. The book of the modulator with its tally: every record both keep is joint and the modulator's own
    record is own. A step of the modulator alone is a step local to the modulator. No run of local steps
    makes a recorded knock, and none undoes one.
 6. The book of a context in word form, where the records are the places and each is its place's own: no
    record is joint, costs add, and every state of the book is reached from every state by local steps.
    This is the codebank's reversible case.
 7. Two states that differ only in the records both keep read alike at the modulator after every common
    run, and the difference is never lost.
what this shows, and what it does not:
 - Locality protects a recorded knock from every local step. It does not make the next record a fresh one.
   That needs one more premise: that no recording unmakes a record (statement 1). The recorder of statement
   4 breaks that premise and its four recorded knocks come back.
 - So the two readings of the second way of booking part on these two recorders. Read of the records a
   process keeps, the reusing recorder is billed for two records however many knocks it records. Read of
   steps, each of its recordings is billed. Which is meant is the author's open item; it is NOT decided
   here.
 - Statement 7 is the SHAPE of edge M1b's premise 3 only if the stored outputs there are the modulator's own
   cells. If the records both keep count as stored outputs, the premise is not met. The seeker seat's pair
   is not on file at this seat and nothing here is matched to it.
 - The recorder has no cells of its own; it is not a second context of marks. No mark world on file has a
   joint record.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass213_the_modulator_with_a_recorder_output.txt.
-/
import Definitions.Def_APFMark_TheModulatorWithARecorderOfItsKnocksATallyAndARecorderThatReusesTwoRecords
import Theorems.Thm_APFMark_in_a_book_of_records_a_state_is_reached_by_local_steps_exactly_when_the_joint_records_agree_and_two_interfaces_cost_more_together_exactly_when_some_state_is_beyond_local_recovery
import Theorems.Thm_APFMark_in_word_form_a_settled_rings_own_steps_turn_nothing_each_quarter_turn_comes_with_the_feed_backs_record_holding_is_booked_once_and_M1bs_premises_1_3_and_5_are_tried

set_option autoImplicit false

namespace APFMark.Words

open LawsOfForm APFPaper1.Continuation
open APFMark.Inside (modulator knockIn cellIn readsCell)
open APFMark.Joint (jointRec ownTo localStep locallyReached)

/-! ## Records that are never unmade -/

/-- If no recording unmakes a record and every recording changes what is recorded, then after n
recordings at least n records more are kept. -/
theorem records_never_unmade_and_changed_at_every_recording_grow_by_one_at_least_each_time
    {ρ : Type} (c : Nat → Finset ρ) (hkeep : ∀ n, c n ⊆ c (n + 1)) (hchg : ∀ n, c (n + 1) ≠ c n)
    (n : Nat) : (c 0).card + n ≤ (c n).card := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hkeep n, (hchg n).symm⟩)
    omega

/-- Under the same two conditions no two stages are alike. -/
theorem records_never_unmade_and_changed_at_every_recording_are_alike_at_no_two_stages
    {ρ : Type} (c : Nat → Finset ρ) (hkeep : ∀ n, c n ⊆ c (n + 1)) (hchg : ∀ n, c (n + 1) ≠ c n)
    (m n : Nat) (h : m < n) : c m ≠ c n := by
  have k : (c m).card + (n - m) ≤ (c (m + (n - m))).card :=
    records_never_unmade_and_changed_at_every_recording_grow_by_one_at_least_each_time
      (fun k => c (m + k)) (fun k => hkeep (m + k)) (fun k => hchg (m + k)) (n - m)
  intro e
  have e2 : m + (n - m) = n := by omega
  rw [e2, ← e] at k
  omega

/-! ## The tally -/

/-- The record a recorded knock takes is not yet kept. -/
theorem the_record_a_recorded_knock_takes_is_not_yet_kept (c : Finset Nat) : freshRec c ∉ c := by
  intro h
  have h2 : c.sup id + 1 ≤ c.sup id := Finset.le_sup (f := id) h
  omega

/-- A step of the modulator alone leaves every record both keep. -/
theorem a_step_of_the_modulator_alone_leaves_every_record_both_keep
    (w : APFMark.Inside.Wire modulator.dims) (s : WithTally) : (aloneStep w s).2 = s.2 :=
  rfl

/-- A recorded knock keeps one record more and unmakes none. -/
theorem a_recorded_knock_keeps_one_record_more_and_unmakes_none (a : Expr) (s : WithTally) :
    s.2 ⊆ (recordedKnock a s).2 ∧ (recordedKnock a s).2.card = s.2.card + 1 :=
  ⟨Finset.subset_insert _ _,
    Finset.card_insert_of_notMem (the_record_a_recorded_knock_takes_is_not_yet_kept s.2)⟩

/-- A run keeps one record more for each recorded knock in it and unmakes none, whatever steps of the
modulator alone come between. -/
theorem a_run_keeps_one_record_more_for_each_recorded_knock_and_unmakes_none (a : Expr)
    (l : List (Option (APFMark.Inside.Wire modulator.dims))) (s : WithTally) :
    s.2 ⊆ (runMoves a l s).2 ∧ (runMoves a l s).2.card = s.2.card + recordedIn l := by
  induction l generalizing s with
  | nil => exact ⟨Finset.Subset.refl _, rfl⟩
  | cons m l ih =>
    cases m with
    | none =>
      have h := ih (recordedKnock a s)
      have k := a_recorded_knock_keeps_one_record_more_and_unmakes_none a s
      refine ⟨k.1.trans h.1, ?_⟩
      show (runMoves a l (recordedKnock a s)).2.card = s.2.card + (recordedIn l + 1)
      rw [h.2, k.2]
      omega
    | some w => exact ih (aloneStep w s)

/-- A run with a recorded knock in it never comes back. -/
theorem a_run_with_a_recorded_knock_in_it_never_comes_back (a : Expr)
    (l : List (Option (APFMark.Inside.Wire modulator.dims))) (s : WithTally)
    (h : 0 < recordedIn l) : runMoves a l s ≠ s := by
  intro e
  have k := (a_run_keeps_one_record_more_for_each_recorded_knock_and_unmakes_none a l s).2
  rw [e] at k
  omega

/-- Any number of recorded knocks knock the modulator as often and keep as many records more. -/
theorem any_number_of_recorded_knocks_knock_the_modulator_as_often_and_keep_as_many_records_more
    (a : Expr) (n : Nat) (s : WithTally) :
    ((recordedKnock a)^[n] s).1 = (knockIn a)^[n] s.1 ∧
      ((recordedKnock a)^[n] s).2.card = s.2.card + n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨congrArg (knockIn a) ih.1, ?_⟩
    rw [(a_recorded_knock_keeps_one_record_more_and_unmakes_none a _).2, ih.2]
    omega

/-- With the ring settled, four recorded knocks bring the modulator back to a state that the same words
can follow, with four records more kept, and the whole does not come back. -/
theorem with_the_ring_settled_four_recorded_knocks_bring_the_modulator_back_and_the_whole_does_not_come_back
    (s : WithTally) (hz : APFPaper5.K1.SideAndRing.held (readsCell s.1)) :
    InClass modulator ((recordedKnock cellIn)^[4] s).1 = InClass modulator s.1 ∧
      ((recordedKnock cellIn)^[4] s).2.card = s.2.card + 4 ∧
      (recordedKnock cellIn)^[4] s ≠ s := by
  have h :=
    any_number_of_recorded_knocks_knock_the_modulator_as_often_and_keep_as_many_records_more cellIn 4 s
  have k :=
    (with_the_ring_settled_four_knocks_run_back_to_the_same_physical_state_and_fewer_do_not s.1
      hz).2.2.2.1
  refine ⟨?_, h.2, ?_⟩
  · rw [h.1]
    exact k
  · intro e
    have h2 := h.2
    rw [e] at h2
    omega

/-! ## A recorder that reuses its records -/

/-- Every count changes the two records; one, two and three counts leave them other than they were;
four counts come round. -/
theorem every_count_changes_the_two_records_and_four_counts_come_round (c : Bool × Bool) :
    countUp c ≠ c ∧ countUp (countUp c) ≠ c ∧ countUp (countUp (countUp c)) ≠ c ∧
      countUp (countUp (countUp (countUp c))) = c := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- One of the counts unmakes a record. -/
theorem one_of_the_counts_unmakes_a_record : (countUp (true, false)).1 = false := rfl

/-- Any number of recorded knocks with the reusing recorder knock the modulator as often and count as
often. -/
theorem any_number_of_recorded_knocks_with_the_reusing_recorder_knock_and_count_as_often
    (a : Expr) (n : Nat) (s : St modulator × (Bool × Bool)) :
    (recordedKnockReusing a)^[n] s = ((knockIn a)^[n] s.1, countUp^[n] s.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    rfl

/-- With the ring settled, four recorded knocks with the reusing recorder bring back both what can
follow the modulator and the two records; one, two and three leave the records other than they were;
and every recorded knock changes what is recorded. -/
theorem with_the_ring_settled_four_recorded_knocks_with_the_reusing_recorder_come_back_and_each_one_changes_what_is_recorded
    (s : St modulator × (Bool × Bool)) (hz : APFPaper5.K1.SideAndRing.held (readsCell s.1)) :
    InClass modulator ((recordedKnockReusing cellIn)^[4] s).1 = InClass modulator s.1 ∧
      ((recordedKnockReusing cellIn)^[4] s).2 = s.2 ∧
      (∀ n, 0 < n → n < 4 → ((recordedKnockReusing cellIn)^[n] s).2 ≠ s.2) ∧
      ∀ n, ((recordedKnockReusing cellIn)^[n + 1] s).2 ≠ ((recordedKnockReusing cellIn)^[n] s).2 := by
  have k :=
    (with_the_ring_settled_four_knocks_run_back_to_the_same_physical_state_and_fewer_do_not s.1
      hz).2.2.2.1
  have c := every_count_changes_the_two_records_and_four_counts_come_round s.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [any_number_of_recorded_knocks_with_the_reusing_recorder_knock_and_count_as_often]
    exact k
  · rw [any_number_of_recorded_knocks_with_the_reusing_recorder_knock_and_count_as_often]
    exact c.2.2.2
  · intro n h0 h4
    rw [any_number_of_recorded_knocks_with_the_reusing_recorder_knock_and_count_as_often]
    obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · exact c.1
    · exact c.2.1
    · exact c.2.2.1
  · intro n
    rw [any_number_of_recorded_knocks_with_the_reusing_recorder_knock_and_count_as_often,
      any_number_of_recorded_knocks_with_the_reusing_recorder_knock_and_count_as_often]
    show countUp^[n + 1] s.2 ≠ countUp^[n] s.2
    rw [Function.iterate_succ_apply']
    exact (every_count_changes_the_two_records_and_four_counts_come_round (countUp^[n] s.2)).1

/-! ## The book of the modulator with its tally -/

/-- Every record both keep is joint, and the modulator's own record is own. -/
theorem in_the_book_of_the_modulator_with_its_tally_every_record_both_keep_is_joint_and_the_modulators_record_is_own :
    (∀ k : Nat, jointRec tallyParty (some k)) ∧ ownTo tallyParty false none := by
  refine ⟨?_, ?_⟩
  · intro k i h
    cases i
    · exact Bool.noConfusion (h true trivial)
    · exact Bool.noConfusion (h false trivial)
  · intro j hj
    exact hj

/-- A step of the modulator alone is a step local to the modulator. -/
theorem a_step_of_the_modulator_alone_is_a_step_local_to_the_modulator
    (w : APFMark.Inside.Wire modulator.dims) (s : WithTally) :
    localStep tallyParty false (bookOf s) (bookOf (aloneStep w s)) := by
  intro r hr
  cases r with
  | none => exact absurd (fun j hj => hj) hr
  | some k => rfl

/-- No run of local steps makes a recorded knock, and none undoes one. -/
theorem no_run_of_local_steps_makes_a_recorded_knock_and_none_undoes_one (a : Expr) (s : WithTally) :
    ¬ locallyReached tallyParty (bookOf s) (bookOf (recordedKnock a s)) ∧
      ¬ locallyReached tallyParty (bookOf (recordedKnock a s)) (bookOf s) := by
  refine
    APFMark.Joint.a_state_that_keeps_a_joint_record_and_one_that_does_not_are_not_reached_from_one_another
      tallyParty (some (freshRec s.2))
      (in_the_book_of_the_modulator_with_its_tally_every_record_both_keep_is_joint_and_the_modulators_record_is_own.1
        _)
      (bookOf s) (bookOf (recordedKnock a s)) ?_ ?_
  · show decide (freshRec s.2 ∈ s.2) = false
    exact decide_eq_false (the_record_a_recorded_knock_takes_is_not_yet_kept s.2)
  · show decide (freshRec s.2 ∈ insert (freshRec s.2) s.2) = true
    exact decide_eq_true (Finset.mem_insert_self _ _)

/-! ## The world in word form is the reversible case -/

/-- The book of a context in word form: its records are its places and each is its place's own. So no
record is joint, two families of places cost together, with their common part, what they cost apart,
and every state of the book is reached from every state by local steps. -/
theorem the_book_of_a_context_in_word_form_has_no_joint_record_its_costs_add_and_every_state_of_it_is_reached_from_every_state
    (g : Ctx) :
    (∀ a : Fin (g.dims.1 + 1), ¬ jointRec (fun i b : Fin (g.dims.1 + 1) => i = b) a) ∧
      (∀ S T : Set (Fin (g.dims.1 + 1)),
        APFMark.Joint.jointCost (fun i b : Fin (g.dims.1 + 1) => i = b) (S ∪ T) +
            APFMark.Joint.jointCost (fun i b : Fin (g.dims.1 + 1) => i = b) (S ∩ T) =
          APFMark.Joint.jointCost (fun i b : Fin (g.dims.1 + 1) => i = b) S +
            APFMark.Joint.jointCost (fun i b : Fin (g.dims.1 + 1) => i = b) T) ∧
      ∀ x y : Fin (g.dims.1 + 1) → Bool,
        locallyReached (fun i b : Fin (g.dims.1 + 1) => i = b) x y := by
  have hown : ∀ a : Fin (g.dims.1 + 1),
      ∃ i, ownTo (fun i b : Fin (g.dims.1 + 1) => i = b) i a := fun a => ⟨a, fun j hj => hj⟩
  have k :=
    APFMark.Joint.when_every_record_is_own_to_some_interface_costs_add_and_every_state_is_reached_from_every_state
      (fun i b : Fin (g.dims.1 + 1) => i = b) hown
  refine ⟨fun a ha => ?_, k.1, k.2⟩
  obtain ⟨i0, hi0⟩ := hown a
  exact ha i0 hi0

/-! ## A difference carried only by the records both keep -/

/-- A recorded knock keeps two tallies apart. -/
theorem a_recorded_knock_keeps_two_tallies_apart (c c' : Finset Nat)
    (h : insert (freshRec c) c = insert (freshRec c') c') : c = c' := by
  have s1 : (insert (freshRec c) c).sup id = freshRec c := by
    rw [Finset.sup_insert]
    exact sup_eq_left.mpr (Nat.le_succ _)
  have s2 : (insert (freshRec c') c').sup id = freshRec c' := by
    rw [Finset.sup_insert]
    exact sup_eq_left.mpr (Nat.le_succ _)
  have ef : freshRec c = freshRec c' :=
    calc freshRec c = (insert (freshRec c) c).sup id := s1.symm
      _ = (insert (freshRec c') c').sup id := by rw [h]
      _ = freshRec c' := s2
  have e1 := Finset.erase_insert (the_record_a_recorded_knock_takes_is_not_yet_kept c)
  have e2 := Finset.erase_insert (the_record_a_recorded_knock_takes_is_not_yet_kept c')
  calc c = (insert (freshRec c) c).erase (freshRec c) := e1.symm
    _ = (insert (freshRec c') c').erase (freshRec c') := by rw [h, ef]
    _ = c' := e2

/-- Two states that differ only in the records both keep read alike at the modulator after every common
run, and the difference is never lost. -/
theorem two_states_that_differ_only_in_the_records_both_keep_are_alike_at_the_modulator_after_every_common_run_and_stay_different
    (a : Expr) (l : List (Option (APFMark.Inside.Wire modulator.dims))) (z : St modulator)
    (c c' : Finset Nat) (h : c ≠ c') :
    (runMoves a l (z, c)).1 = (runMoves a l (z, c')).1 ∧
      (runMoves a l (z, c)).2 ≠ (runMoves a l (z, c')).2 := by
  induction l generalizing z c c' with
  | nil => exact ⟨rfl, h⟩
  | cons m l ih =>
    cases m with
    | none =>
      exact ih (knockIn a z) (insert (freshRec c) c) (insert (freshRec c') c')
        (fun e => h (a_recorded_knock_keeps_two_tallies_apart c c' e))
    | some w => exact ih (APFMark.Inside.runWire modulator.dims w z) c c' h

end APFMark.Words
