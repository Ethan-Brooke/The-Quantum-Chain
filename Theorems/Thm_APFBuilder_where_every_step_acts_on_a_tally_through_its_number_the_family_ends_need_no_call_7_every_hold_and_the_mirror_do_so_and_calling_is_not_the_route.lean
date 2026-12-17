/-
APF Foundation Ledger — theorem node (the builder, research under record 196, 2026-12-16; not gated, not reviewed, not proposed for landing)
name: APFBuilder_where_every_step_acts_on_a_tally_through_its_number_the_family_ends_need_no_call_7_every_hold_and_the_mirror_do_so_and_calling_is_not_the_route
title: Where every step acts on a tally through its number, the family ends need no call 7; every hold on file, and
 the mirror, act so
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-13.1, sha256 c7bf7eea…37d8.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 18:35 ("istnt b01 the law of calling?") and 18:37 ("no, you do it"),
 after this seat offered the calculus's own rule, forms of equal value are one, carried to continuations, as a route
 to call 7. A direction, not a ruling. Built on Sib's files of 12 December: call 7 at the ends (Sib 429: call 7 there
 carries exactly D-OM, one profile for one oriented multiplicity; B01 with the sentence does not give it; D-OM is the
 raw form's law), calling against the raw form (calling and the undoing cannot meet in a move that does anything),
 and a step keeping K1's score (D-OM from steps that keep the score, the open step being whether every step keeps
 it). Used: the master's WayN, numN, knockedN, oppN, omult, tallyHerm, ReadsOnlyOrientedMultiplicity,
 a_knocked_tallys_number_is_i_times (row 528), one number iff one oriented multiplicity, tallyHerm_renamed, Sib's
 a_step_that_keeps_the_score_keeps_one_number and one_profile_for_one_oriented_multiplicity_gives_the_ends_with_no_call_7.
status: PROVED (standard axioms). No definitions.
statement: in words. A tally's number is one Gaussian number for each ring. A step "acts through the number" when
 tallies of one number go to tallies of one number.
 1. Along a run of steps that each act through the number, one number stays one number.
 2. Where every step acts through the number and every record reads only oriented multiplicity (the installed
    sentence), tallies of one oriented multiplicity read alike after every run.
 3. So, with a family's profile read as what the records read after each run, the ends at one drawing and at one
    oriented multiplicity hold with no call 7.
 4. A step that keeps K1's score acts through the number: 3 contains Sib's statement 8.
 5. A tally's number on a ring is read from that ring's ways alone.
 6. Knocking one ring alone turns that ring's number by i and leaves the others.
 7. So knocking one ring alone acts through the number, and keeps K1's score.
 8. The mirror, turning one output of one ring over alone, sends that ring's number to its conjugate.
 9. So the mirror acts through the number, though records 179 and 193 put it out of the holds.
 10. The holds on file as they act on tallies, knocking any one ring and renaming the rings, keep K1's score; so
     where every step is one of them, the family ends hold with no call 7.
note: What it shows. On the author's question: calling is not the route. Sib's calling file shows calling and the
 undoing cannot meet in a move that does anything, and the installed sentence says oriented multiplicity is not said
 of the calculus. The calculus's "equal value, one form", carried to continuations at the raw form's value, is the
 raw form's law itself (Sib 429, statement 7): a restatement, not a derivation. What does the work is a premise
 about single steps: each step a family takes acts on its tally through its number (1 to 3). Sib's premise that
 every step keeps K1's score implies it (4); the mirror meets it too, though it is no hold (8, 9). Every hold on
 file meets it (6, 7, 10). So call 7 at the family ends can be traded for one sentence about steps: "a process
 that keeps no record acts on what is held only through its number". That sentence is not derived here, and no
 installed sentence gives it (Sib 429, statement 4: there a continuation tells apart two families of one number).
 Call 7 also grounds the grid's end, which this file does not reach. No count change is claimed. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_step_keeping_K1s_score_keeps_one_number_so_steps_keeping_it_with_records_reading_only_oriented_multiplicity_give_one_profile_for_one_oriented_multiplicity_with_no_call_7

set_option autoImplicit false

namespace APFBuilder.CallSevenFromSteps

open APFOccupant.AnyRings APFSib.K1OnRecordsOfTallies APFOriented

variable {n : ℕ}

/-- 1. **Along a run of steps that act through the number, one number stays one number.** -/
theorem along_a_run_of_steps_that_act_through_the_number_one_number_stays_one_number {S : Type*}
    (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (hact : ∀ s t t', numN t = numN t' → numN (act s t) = numN (act s t'))
    (run : List S) (t t' : WayN n → ℤ) (h : numN t = numN t') :
    numN (run.foldr act t) = numN (run.foldr act t') := by
  induction run with
  | nil => simpa using h
  | cons s run ih => simp only [List.foldr_cons]; exact hact s _ _ ih

/-- 2. **One profile for one oriented multiplicity, from steps that act through the number.** -/
theorem steps_that_act_through_the_number_with_records_reading_only_oriented_multiplicity_give_one_profile
    {S κ : Type*} (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (hact : ∀ s t t', numN t = numN t' → numN (act s t) = numN (act s t'))
    (ρ : κ → (WayN n → ℤ) → Bool) (hOM : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (t t' : WayN n → ℤ) (h : omult oppN t = omult oppN t') (run : List S) (k : κ) :
    ρ k (run.foldr act t) = ρ k (run.foldr act t') := by
  apply hOM k
  rw [← APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity]
  exact along_a_run_of_steps_that_act_through_the_number_one_number_stays_one_number act hact run t t'
    ((APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity t t').2 h)

/-- 3. **The family ends with no call 7, where every step acts through the number.** -/
theorem where_every_step_acts_through_the_number_the_family_ends_hold_with_no_call_7
    {S κ : Type*} (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (hact : ∀ s t t', numN t = numN t' → numN (act s t) = numN (act s t'))
    (ρ : κ → (WayN n → ℤ) → Bool) (hOM : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (F F' : FamilyN n) :
    (tallyN F = tallyN F' →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) ∧
      (omult oppN (tallyN F) = omult oppN (tallyN F') →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) :=
  APFSib.MobiusOccupant.CallSeven.one_profile_for_one_oriented_multiplicity_gives_the_ends_with_no_call_7
    oppN tallyN (fun G (q : List S × κ) => ρ q.2 (q.1.foldr act (tallyN G)) = true)
    (fun G G' h => funext fun q => by
      simp only [steps_that_act_through_the_number_with_records_reading_only_oriented_multiplicity_give_one_profile
        act hact ρ hOM _ _ h q.1 q.2]) F F'

/-- 4. **A step that keeps K1's score acts through the number.** So statement 3 contains Sib's statement 8. -/
theorem a_step_that_keeps_the_score_acts_through_the_number (f : (WayN n → ℤ) → (WayN n → ℤ))
    (hf : ∀ t t', tallyHerm (f t) (f t') = tallyHerm t t') (t t' : WayN n → ℤ) (h : numN t = numN t') :
    numN (f t) = numN (f t') :=
  APFSib.MobiusOccupant.ScoreKeepsNumbers.a_step_that_keeps_the_score_keeps_one_number f hf t t' h

/-- 5. **A tally's number on a ring is read from that ring's ways alone.** -/
theorem a_tallys_number_on_a_ring_is_read_from_that_rings_ways (t t' : WayN n → ℤ) (k : Fin n)
    (h : ∀ ab : Bool × Bool, t (k, ab) = t' (k, ab)) : numN t k = numN t' k := by
  simp only [numN, h]

/-- 6. **Knocking one ring alone turns that ring's number by `i` and leaves the others.** -/
theorem knocking_one_ring_alone_turns_its_number_by_i (t : WayN n → ℤ) (j : Fin n) :
    numN (fun v : WayN n => if v.1 = j then t (v.1, v.2.2, !v.2.1) else t v) =
      fun k => if k = j then ⟨0, 1⟩ * numN t k else numN t k := by
  funext k
  split_ifs with hk
  · subst hk
    rw [show (⟨0, 1⟩ : GaussianInt) * numN t k = numN (knockedN t) k by
      rw [a_knocked_tallys_number_is_i_times]]
    exact a_tallys_number_on_a_ring_is_read_from_that_rings_ways _ _ k fun ab => by simp [knockedN]
  · exact a_tallys_number_on_a_ring_is_read_from_that_rings_ways _ _ k fun ab => by simp [hk]

/-- 7. **Knocking one ring alone acts through the number, and keeps K1's score.** -/
theorem knocking_one_ring_alone_acts_through_the_number_and_keeps_the_score (j : Fin n) :
    (∀ t t' : WayN n → ℤ, numN t = numN t' →
        numN (fun v : WayN n => if v.1 = j then t (v.1, v.2.2, !v.2.1) else t v) =
          numN (fun v : WayN n => if v.1 = j then t' (v.1, v.2.2, !v.2.1) else t' v)) ∧
      ∀ t t' : WayN n → ℤ,
        tallyHerm (fun v : WayN n => if v.1 = j then t (v.1, v.2.2, !v.2.1) else t v)
          (fun v : WayN n => if v.1 = j then t' (v.1, v.2.2, !v.2.1) else t' v) = tallyHerm t t' := by
  refine ⟨fun t t' h => ?_, fun t t' => ?_⟩
  · rw [knocking_one_ring_alone_turns_its_number_by_i, knocking_one_ring_alone_turns_its_number_by_i, h]
  · simp only [tallyHerm, knocking_one_ring_alone_turns_its_number_by_i]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · have hI : star (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 := by decide
      rw [star_mul']
      linear_combination (star (numN t k) * numN t' k) * hI
    · rfl

/-- 8. **The mirror, turning one output of one ring over alone, sends that ring's number to its conjugate.** -/
theorem the_mirror_on_one_ring_conjugates_its_number (t : WayN n → ℤ) (j : Fin n) :
    numN (fun v : WayN n => if v.1 = j then t (v.1, v.2.1, !v.2.2) else t v) =
      fun k => if k = j then star (numN t k) else numN t k := by
  funext k
  split_ifs with hk
  · subst hk
    apply Zsqrtd.ext
    · simp [numN, Fintype.sum_prod_type, APFMark.Inside.signZ]
      ring
    · simp [numN, Fintype.sum_prod_type, APFMark.Inside.signZ]
      ring
  · exact a_tallys_number_on_a_ring_is_read_from_that_rings_ways _ _ k fun ab => by simp [hk]

/-- 9. **So the mirror acts through the number,** though records 179 and 193 put it out of the holds. -/
theorem the_mirror_acts_through_the_number (j : Fin n) (t t' : WayN n → ℤ) (h : numN t = numN t') :
    numN (fun v : WayN n => if v.1 = j then t (v.1, v.2.1, !v.2.2) else t v) =
      numN (fun v : WayN n => if v.1 = j then t' (v.1, v.2.1, !v.2.2) else t' v) := by
  rw [the_mirror_on_one_ring_conjugates_its_number, the_mirror_on_one_ring_conjugates_its_number, h]

/-- 10. **The holds on file, as they act on tallies, keep K1's score; where every step is one of them, the
family ends hold with no call 7.** A step is knocking one ring (`Sum.inl j`) or renaming the rings (`Sum.inr σ`). -/
theorem where_every_step_is_a_knock_of_one_ring_or_a_renaming_the_family_ends_hold_with_no_call_7
    {κ : Type*} (ρ : κ → (WayN n → ℤ) → Bool) (hOM : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (F F' : FamilyN n) :
    let act : Fin n ⊕ Equiv.Perm (Fin n) → (WayN n → ℤ) → (WayN n → ℤ) := fun s t =>
      Sum.elim (fun j (v : WayN n) => if v.1 = j then t (v.1, v.2.2, !v.2.1) else t v)
        (fun σ (v : WayN n) => t (σ v.1, v.2)) s
    (∀ s t t', tallyHerm (act s t) (act s t') = tallyHerm t t') ∧
      (omult oppN (tallyN F) = omult oppN (tallyN F') →
        (fun q : List (Fin n ⊕ Equiv.Perm (Fin n)) × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) := by
  intro act
  have hkeep : ∀ s t t', tallyHerm (act s t) (act s t') = tallyHerm t t' := by
    intro s t t'
    cases s with
    | inl j => exact (knocking_one_ring_alone_acts_through_the_number_and_keeps_the_score j).2 t t'
    | inr σ => exact APFSib.RenamingOnTallies.tallyHerm_renamed σ t t'
  refine ⟨hkeep, ?_⟩
  exact (where_every_step_acts_through_the_number_the_family_ends_hold_with_no_call_7 act
    (fun s t t' h => a_step_that_keeps_the_score_acts_through_the_number (act s) (hkeep s) t t' h) ρ hOM F F').2

end APFBuilder.CallSevenFromSteps
