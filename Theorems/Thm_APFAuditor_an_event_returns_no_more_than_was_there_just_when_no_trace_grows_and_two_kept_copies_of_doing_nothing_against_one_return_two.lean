/-
name: APFAuditor_an_event_returns_no_more_than_was_there_just_when_no_trace_grows_and_two_kept_copies_of_doing_nothing_against_one_return_two
title: An event returns no more than was there just when no trace grows, and two kept copies of doing nothing against one return two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 291, Closet 20514f860, auditor/291/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For the events of row 4321 on a member of n held rings.
 1. table_eq, account: what an event returns is a sum of entries of whole bills over a sum of whole bills that is above nought. Each entry is the bill of one
    fresh prepared, run and tested trial, less half its reference's whole bill.
 2. exact_domain: it returns no more than was there on every preparation just when no positive readout's trace grows.
 3. two_copies: two branches that do nothing, kept apart and measured against one, are completely positive and return 2. Measured against two they return 1.
 4. short_class: a question strongly equal to one of length at most L is an event with its complement, as in every_question_is_an_event_with_its_complement.
note: The Auditor: so the type Event alone does not say that an event is a physical one. The lengths N and L are part of the experiment, and a physical event returns
 at most one on every preparation. A share of bills supplies no law of frequencies. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_WhatABranchsOwnEndsPayAsASumOfEntriesOfWholeBills
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
import Definitions.Def_APFSib_OneEventAfterAnother
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily

set_option autoImplicit false

namespace APFAuditor.Account291

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

open APFSib.K5OnTheOccupant APFAuditor.Fixed284

variable {n : ℕ} (e : NNReal) (T : Outs n → List (Hold n))

theorem table_eq (hT : ∀ o, Tests (T o) o) (P : List (Outs n)) (S : Branch n) :
    paidTable e T P S = ownScore (e : ℝ) T S P := by
  rw [ownScore, APFBuilder.K2OneRun.a_familys_score_is_its_members_sum _ T hT]
  simp only [paidTable, entry_eq]

theorem account (hT : ∀ o, Tests (T o) o) (he : 0 < e) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (E : Event n) (P : Prep n) :
    0 < N * paidTable e T P.1 (reference n L) ∧
    (E.map (paidTable e T P.1)).sum / (N * paidTable e T P.1 (reference n L)) =
      (actOf N L E (density P)).trace.re := by
  have a := what_an_event_returns (e : ℝ) (by exact_mod_cast he) T hT N L hN hL E P
  have b : paidTable e T P.1 = fun S => ownScore (e : ℝ) T S P.1 :=
    funext (table_eq e T hT P.1)
  rw [b]
  refine ⟨?_, a.1⟩
  change 0 < (N : ℝ) * ownScore (e : ℝ) T (reference n L) P.1
  rw [ownScore_eq (e : ℝ) T hT, reference_num, conjTranspose_smul, conjTranspose_one,
    smul_mul_smul_comm, mul_one, map_smul, smul_eq_mul, star_trivial]
  have hs := size_pos P
  positivity

theorem exact_domain (hT : ∀ o, Tests (T o) o) (he : 0 < e) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (E : Event n) :
    (∀ P : Prep n, returnedBy (e : ℝ) T N L E P.1 ≤ 1) ↔
      ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf N L E Z).trace.re ≤ Z.trace.re := by
  have ha := the_bills_keep_the_account (e : ℝ) (by exact_mod_cast he) T hT N L hN hL E
  refine ⟨fun h => ha.2.1 (ha.1.1 h), fun h P => ?_⟩
  have x := h (density P) (density_facts P).1
  rw [(density_facts P).2.1, Complex.one_re] at x
  rw [(what_an_event_returns (e : ℝ) (by exact_mod_cast he) T hT N L hN hL E P).1]
  exact x

/-- Two separately retained identity branches against a single reference.
    Each run is available. Their sum is CP but returns twice the unit. -/
theorem two_copies (hT : ∀ o, Tests (T o) o) (he : 0 < e) (P : Prep n) :
    let E : Event n := [[[]],[[]]]
    CompletelyPositive (actOf 1 1 E) ∧ returnedBy (e : ℝ) T 1 1 E P.1 = 2 ∧
      returnedBy (e : ℝ) T 2 1 E P.1 = 1 := by
  intro E
  have h := (account e T hT he 1 1 le_rfl le_rfl E P).1
  have d : 0 < ownScore (e : ℝ) T ([[]] : Branch n) P.1 := by
    rw [table_eq e T hT] at h
    simpa [reference] using h
  refine ⟨(every_event_is_completely_positive 1 1 E).2, ?_, ?_⟩
  all_goals
    simp only [returnedBy, E, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      reference, List.replicate_succ, List.replicate_zero, Nat.cast_one, Nat.cast_ofNat, one_mul]
    field_simp
    ring

theorem short_class (hT : ∀ o, Tests (T o) o) (he : 0 < e)
    (L : ℕ) (hL : 1 ≤ L) (S Un : Branch n) (strong : StrongEq (e : ℝ) T S Un) (short : Un.length ≤ L) :
    ∃ yes no : Event n, backOf L 2 yes = effectAt L S ∧ backOf L 2 no = 1 - effectAt L S ∧
      backOf L 2 (yes ++ no) = 1 ∧ ∀ P : Prep n,
        returnedBy (e : ℝ) T L 2 yes P.1 = shareAt (e : ℝ) T L P.1 S ∧
        returnedBy (e : ℝ) T L 2 no P.1 = 1 - shareAt (e : ℝ) T L P.1 S := by
  have h := fun P => a_question_descends (e : ℝ) (by exact_mod_cast he) T hT L S Un strong P P (fun _ => rfl)
  obtain ⟨y, z, hy, hz, heq, ret⟩ := every_question_is_an_event_with_its_complement
    (e : ℝ) (by exact_mod_cast he) T hT L hL Un short
  rw [(h []).2.2.1]
  refine ⟨y, z, hy, hz, heq, fun P => ?_⟩
  rw [(h P.1).2.1]
  exact ret P

end APFAuditor.Account291
