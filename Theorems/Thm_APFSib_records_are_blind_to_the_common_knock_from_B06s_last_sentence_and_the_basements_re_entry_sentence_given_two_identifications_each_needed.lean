/-
APF Foundation Ledger — theorem node (Sib, atom pass 2, 2026-12-11; not gated, not reviewed)
name: APFSib_records_are_blind_to_the_common_knock_from_B06s_last_sentence_and_the_basements_re_entry_sentence_given_two_identifications_each_needed
title: Records are blind to the common knock, from B06's last sentence and the basement's re-entry sentence, given two
 identifications, each needed
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 14:28 ("proceed"). MSG sib 366 named the route to atom AT10 from AT49 (B06,
 sentence 11) and AT51 (the basement's re-entry sentence), and Auditor 081 named its two guards. Built on this
 packet's definitions, the master's knock on a place's two outputs (record 122's run of knocks) and counting pass 4
 (a reading of a pair that crossing both leaves unchanged reads only whether the two agree).
status: PROVED (standard axioms).
statement: in words.
 1. (The route.) If a process that keeps no record changes nothing recorded (AT49), and the re-entry of the mark round
    the occupant's own cell keeps no record of any distinction the occupant records when that mark is unrecorded
    (AT51), then the common knock changes nothing recorded, given three more hypotheses, all named:
    (ID1) every record the occupant's own step keeps is a record the occupant keeps;
    (scope) the occupant keeps no record of the mark round its own cell;
    (ID2) the common knock is that mark's re-entry.
 2. (Runs.) A process that changes nothing recorded, done any number of times, changes nothing recorded; so under 1
    every run of knocks (record 122's hold) changes nothing recorded.
 3. (AT10 as the counting line states it.) On a place's two outputs, a recorded reading that the knock leaves
    unchanged is left unchanged by crossing both (the knock twice), so it reads at most whether the two agree.
 4. (Sharper, on one place's two outputs alone.) A reading of a pair that the knock leaves unchanged reads nothing:
    the knock runs through all four pairs. The agreement is the bound for readings blind to crossing both, not to
    the knock itself.
 5. (A world, two rings.) With two rings knocked together, every hypothesis of 1 holds and a recorded reading still
    reads something: whether the two rings agree. So 4 is a fact of one ring alone, and blindness to the common knock
    leaves the rings' relation readable.
 6 to 9. (Controls: each hypothesis is needed.) In each world below exactly one of ID1, the scope, AT49 and ID2 fails,
    the others hold, and the common knock changes a recorded reading.
note: What it does to AT10. AT10 (records blind to the common knock; at most the agreement on a place's pair) becomes
 a theorem from two installed sentences, AT49 and AT51, under ID1, ID2 and the scope. Those three are now the open
 part, and each is shown needed (6 to 9). ID1 is the exhaustiveness Auditor 081 asked for: it turns AT51's "no record
 of any distinction the occupant does record" into B06's "keeps no record". ID2 identifies the common knock with the
 re-entry of the mark round the occupant's own cell, the occupant's own step (AT05, AT06); it is said of that one
 process, not of every formal phase action (081). The scope is an antecedent, like the no-member-record condition of
 oriented multiplicity. What it does not do: touch the count. Record 153 is out of BASIS 48 (Auditor 068), and AT10
 enters only through R 169 (a) if pass 18's end is used. It shows where AT10's content sits: in ID1, ID2 and the
 scope, beside two installed sentences that no BASIS 48 end otherwise reaches. Item 4 corrects a reading of the
 counting line: "phase-blind records read at most the agreement" is pass 4's bound for blindness to crossing both;
 blindness to the knock on one pair alone reads nothing. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_AnOccupantsRecordsWhatAProcessKeepsB06sLastSentenceAndTheBasementsReEntryOfTheMarkRoundItsOwnCellTyped
import Definitions.Def_APFSib_TwoRingsKnockedTogetherAReadingOfTheFirstOutputAndAProcessThatKeepsARecordWhenItMovesAPairForAtomPass2
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Theorems.Thm_APFSib_records_of_a_counter_read_only_the_clock_its_memory_is_read_by_none_and_counting_gives_the_complex_case_not_the_real_or_the_quaternionic

set_option autoImplicit false

namespace APFSib.RecordBlindRoute

open APFPaper5.K2.RunOfKnocks

/-- **1. The route.** AT49 and AT51, with ID1, the scope and ID2, give: the common knock changes nothing
recorded. -/
theorem records_are_blind_to_the_common_knock {S ι : Type*} (keeps : (S → S) → ι → Prop) (R : ι → Prop)
    (ρ : ι → S → Bool) (cell : ι) (reEntry commonKnock : S → S)
    (h49 : B06LastSentence keeps R ρ) (h51 : ReEntryKeepsNoRecordOfTheOccupants keeps R cell reEntry)
    (hID1 : OwnStepsRecordsAreTheOccupants keeps R reEntry) (hscope : ¬ R cell)
    (hID2 : reEntry = commonKnock) : ChangesNothingRecorded R ρ commonKnock := by
  subst hID2
  exact h49 reEntry fun k hk => h51 hscope k (hID1 k hk) hk

/-- **2a. Done twice:** two processes that change nothing recorded, one after the other, change nothing
recorded. -/
theorem changes_nothing_recorded_comp {S ι : Type*} {R : ι → Prop} {ρ : ι → S → Bool} {P Q : S → S}
    (hP : ChangesNothingRecorded R ρ P) (hQ : ChangesNothingRecorded R ρ Q) :
    ChangesNothingRecorded R ρ (P ∘ Q) := by
  intro k hk s
  simp only [Function.comp]
  rw [hP k hk, hQ k hk]

/-- **2b. Done any number of times.** -/
theorem changes_nothing_recorded_iterate {S ι : Type*} {R : ι → Prop} {ρ : ι → S → Bool} {P : S → S}
    (hP : ChangesNothingRecorded R ρ P) : ∀ n : ℕ, ChangesNothingRecorded R ρ (P^[n]) := by
  intro n
  induction n with
  | zero => intro k _ s; rfl
  | succ m ih =>
    intro k hk s
    rw [Function.iterate_succ_apply, ih k hk, hP k hk]

/-- **2c. Every run of knocks changes nothing recorded,** under the route on a place's two outputs. -/
theorem every_run_of_knocks_changes_nothing_recorded {ι : Type*} (keeps : (Bool × Bool → Bool × Bool) → ι → Prop)
    (R : ι → Prop) (ρ : ι → Bool × Bool → Bool) (cell : ι) (reEntry : Bool × Bool → Bool × Bool)
    (h49 : B06LastSentence keeps R ρ) (h51 : ReEntryKeepsNoRecordOfTheOccupants keeps R cell reEntry)
    (hID1 : OwnStepsRecordsAreTheOccupants keeps R reEntry) (hscope : ¬ R cell) (hID2 : reEntry = knock)
    (h : Bool × Bool → Bool × Bool) (hh : IsRunOfKnocks h) : ChangesNothingRecorded R ρ h := by
  obtain ⟨n, rfl⟩ := hh
  exact changes_nothing_recorded_iterate
    (records_are_blind_to_the_common_knock keeps R ρ cell reEntry knock h49 h51 hID1 hscope hID2) n

/-- The knock twice is crossing both. -/
theorem knock_twice_is_crossing_both (p : Bool × Bool) : knock (knock p) = APFSib.Counting.crossBoth p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

/-- **3. AT10 as the counting line states it:** on a place's two outputs, a recorded reading the knock leaves
unchanged reads at most whether the two agree. -/
theorem each_recorded_reading_reads_at_most_the_agreement {ι : Type*} (R : ι → Prop)
    (ρ : ι → Bool × Bool → Bool) (h : ChangesNothingRecorded R ρ knock) :
    ∀ k, R k → ∃ g : Bool → Bool, ∀ p, ρ k p = g (p.1 == p.2) := by
  intro k hk
  apply APFSib.Counting.a_phase_blind_record_of_a_pair_reads_only_their_agreement (ρ k)
  intro p
  rw [← knock_twice_is_crossing_both, h k hk, h k hk]

/-- **4. Sharper, on one place's two outputs alone:** a reading of a pair that the knock leaves unchanged reads
nothing. -/
theorem a_reading_of_one_pair_blind_to_the_knock_reads_nothing :
    ∀ f : Bool × Bool → Bool, (∀ p, f (knock p) = f p) → ∀ p q, f p = f q := by
  decide

/-- **4'. So each recorded reading of one place's pair, under the route, reads nothing.** -/
theorem each_recorded_reading_of_one_pair_reads_nothing {ι : Type*} (R : ι → Prop)
    (ρ : ι → Bool × Bool → Bool) (h : ChangesNothingRecorded R ρ knock) :
    ∀ k, R k → ∀ p q, ρ k p = ρ k q :=
  fun k hk => a_reading_of_one_pair_blind_to_the_knock_reads_nothing (ρ k) (h k hk)

/-- **5. A world, two rings:** every hypothesis of 1 holds, and a recorded reading still reads whether the two rings
agree. -/
theorem on_two_rings_the_route_holds_and_a_record_reads_whether_the_rings_agree :
    ∃ (keeps : (((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool))) → Bool → Prop)
      (R : Bool → Prop) (ρ : Bool → (Bool × Bool) × (Bool × Bool) → Bool),
      B06LastSentence keeps R ρ ∧ ReEntryKeepsNoRecordOfTheOccupants keeps R false knockBoth ∧
      OwnStepsRecordsAreTheOccupants keeps R knockBoth ∧ ¬ R false ∧
      ChangesNothingRecorded R ρ knockBoth ∧ R true ∧ ∃ s s', ρ true s ≠ ρ true s' := by
  let ρ : Bool → (Bool × Bool) × (Bool × Bool) → Bool := fun _ s => decide (s.1 = s.2)
  let keeps : (((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool))) → Bool → Prop :=
    fun P k => k = true ∧ ∃ s, ρ true (P s) ≠ ρ true s
  have hknock : ∀ s, ρ true (knockBoth s) = ρ true s := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  refine ⟨keeps, fun k => k = true, ρ, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro P hP k hk s
    subst hk
    by_contra hne
    exact hP true ⟨rfl, s, hne⟩
  · intro _ k _ hkeep
    obtain ⟨_, s, hs⟩ := hkeep
    exact hs (hknock s)
  · intro k hk
    exact hk.1
  · simp
  · intro k hk s
    subst hk
    exact hknock s
  · exact ⟨((false, false), (false, false)), ((false, false), (true, false)), by decide⟩

theorem the_knock_changes_the_first_output (R : Fin 3 → Prop) (h2 : R 2) :
    ¬ ChangesNothingRecorded R firstOutput knock := by
  intro h
  have e := h 2 h2 (false, false)
  simp [firstOutput, knock] at e

theorem B06_holds_when_keeping_is_moving (j : Fin 3) (R : Fin 3 → Prop) :
    B06LastSentence (keepsWhenMoving j) R firstOutput := by
  intro P hP k _ s
  have e : P s = s := by
    by_contra hne
    exact hP j ⟨rfl, s, hne⟩
  rw [e]

/-- **6. Control: without ID1.** The knock keeps a record the occupant does not keep; AT49, AT51, the scope and ID2
hold; the knock changes a recorded reading. -/
theorem without_ID1_the_route_fails :
    B06LastSentence (keepsWhenMoving 1) (fun k => k = 2) firstOutput ∧
    ReEntryKeepsNoRecordOfTheOccupants (keepsWhenMoving 1) (fun k => k = 2) 0 knock ∧
    ¬ OwnStepsRecordsAreTheOccupants (keepsWhenMoving 1) (fun k => k = 2) knock ∧
    ¬ (fun k : Fin 3 => k = 2) 0 ∧
    ¬ ChangesNothingRecorded (fun k => k = 2) firstOutput knock := by
  refine ⟨B06_holds_when_keeping_is_moving 1 _, ?_, ?_, by decide, the_knock_changes_the_first_output _ rfl⟩
  · intro _ k hk hkeep
    exact absurd (hk.symm.trans hkeep.1) (by decide)
  · intro h
    have := h 1 ⟨rfl, (false, false), by decide⟩
    exact absurd this (by decide)

/-- **7. Control: without the scope.** The occupant keeps the record of the mark round its own cell, and the knock
keeps it; AT49, AT51 (now empty), ID1 and ID2 hold; the knock changes a recorded reading. -/
theorem without_the_scope_the_route_fails :
    B06LastSentence (keepsWhenMoving 0) (fun k => k = 0 ∨ k = 2) firstOutput ∧
    ReEntryKeepsNoRecordOfTheOccupants (keepsWhenMoving 0) (fun k => k = 0 ∨ k = 2) 0 knock ∧
    OwnStepsRecordsAreTheOccupants (keepsWhenMoving 0) (fun k => k = 0 ∨ k = 2) knock ∧
    (fun k : Fin 3 => k = 0 ∨ k = 2) 0 ∧
    ¬ ChangesNothingRecorded (fun k => k = 0 ∨ k = 2) firstOutput knock := by
  refine ⟨B06_holds_when_keeping_is_moving 0 _, ?_, ?_, Or.inl rfl,
    the_knock_changes_the_first_output _ (Or.inr rfl)⟩
  · intro hn
    exact absurd (Or.inl rfl) hn
  · intro k hk
    exact Or.inl hk.1

/-- **8. Control: without AT49.** No process keeps any record, yet the knock changes a recorded reading; AT51, ID1,
the scope and ID2 hold. -/
theorem without_B06s_last_sentence_the_route_fails :
    ¬ B06LastSentence (fun _ _ => False) (fun k : Fin 3 => k = 2) firstOutput ∧
    ReEntryKeepsNoRecordOfTheOccupants (fun _ _ => False) (fun k : Fin 3 => k = 2) 0 knock ∧
    OwnStepsRecordsAreTheOccupants (fun _ _ => False) (fun k : Fin 3 => k = 2) knock ∧
    ¬ (fun k : Fin 3 => k = 2) 0 ∧
    ¬ ChangesNothingRecorded (fun k : Fin 3 => k = 2) firstOutput knock := by
  refine ⟨?_, fun _ _ _ h => h, fun _ h => h.elim, by decide, the_knock_changes_the_first_output _ rfl⟩
  intro h
  exact the_knock_changes_the_first_output (fun k => k = 2) rfl (h knock fun _ h => h)

/-- **9. Control: without ID2.** The re-entry is a process that moves nothing, not the knock; AT49, AT51, ID1 and the
scope hold of it; the knock changes a recorded reading. -/
theorem without_ID2_the_route_fails :
    B06LastSentence (keepsWhenMoving 1) (fun k => k = 2) firstOutput ∧
    ReEntryKeepsNoRecordOfTheOccupants (keepsWhenMoving 1) (fun k => k = 2) 0 id ∧
    OwnStepsRecordsAreTheOccupants (keepsWhenMoving 1) (fun k => k = 2) id ∧
    ¬ (fun k : Fin 3 => k = 2) 0 ∧
    (id : Bool × Bool → Bool × Bool) ≠ knock ∧
    ¬ ChangesNothingRecorded (fun k => k = 2) firstOutput knock := by
  refine ⟨B06_holds_when_keeping_is_moving 1 _, ?_, ?_, by decide, ?_,
    the_knock_changes_the_first_output _ rfl⟩
  · intro _ k _ hkeep
    obtain ⟨_, s, hs⟩ := hkeep
    exact hs rfl
  · intro k hkeep
    obtain ⟨_, s, hs⟩ := hkeep
    exact absurd rfl hs
  · intro h
    have := congrFun h (false, false)
    simp [knock] at this

end APFSib.RecordBlindRoute
