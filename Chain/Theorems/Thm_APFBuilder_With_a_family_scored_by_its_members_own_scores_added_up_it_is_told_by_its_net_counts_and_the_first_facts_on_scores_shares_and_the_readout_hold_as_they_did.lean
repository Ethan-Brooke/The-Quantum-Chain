/-
name: APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did
title: With a family scored by its members own scores added up it is told by its net counts and the first facts on scores shares and the readout hold as they did
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 of_one_it_is_the_bill_less_half_the_whole, families_side_by_side_add, one_end, runScore_eq, ownScore_eq, what_an_event_returns, the_bills_keep_the_account, share_of_one_family, paid_eq, the_share_is_a_trace, share_nonneg, the_bills_say, what_is_returned_is_the_states_reading, the_certain_effect, the_two_ended_score_is_a_bill_and_nothing_more, what_no_completed_score_sees_is_the_common_turn, strongly_equivalent_exactly_when_scored_alike, strong_equivalence_is_a_congruence, completed_record_totality_of_families, linear_score_separation, the_closed_readout_quotient.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFSib_merging_as_families_side_by_side_with_no_record_of_which_was_which_and_K1_as_Paper_5_asks_it_on_the_merged_score_run_on_the_rebuilt_occupant
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole
import Theorems.Thm_APFSib_every_event_made_of_merged_closed_runs_of_a_member_is_positive_beside_every_reference_and_what_it_returns_in_whole_bills_is_the_trace_of_what_it_makes
import Theorems.Thm_APFSib_the_share_of_whole_bills_that_an_event_returns_on_families_kept_apart_is_a_trace_and_the_bills_say_which_events_are_questions_and_which_are_changes
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_certain_effect_what_is_returned_the_order_from_families_of_preparations_and_each_states_one_density
import Theorems.Thm_APFSib_The_two_ended_score_is_what_completed_runs_pay_and_the_only_additive_reading_of_matrices_that_says_so_and_the_words_of_K2_and_K3_and_K5_that_carry_it_are_bills
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_strong_equivalence_is_scoring_alike_and_a_congruence_and_completed_records_tell_apart_what_scores_do
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_two_null_spaces_are_equal_with_families_and_the_full_readout_quotient_is_every_complex_map

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFSib.K1Experiments

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

/-- **2. For one reading it is the rule of one completed run:** `eps` for each output that reads marked, less `n eps`,
half of the whole bill. So a family is read by no new rule. -/
theorem of_one_it_is_the_bill_less_half_the_whole (eps : ℝ) (z : Outs n) :
    membersBills eps [z] = eps * (marked z).card - eps * (2 * n) / 2 := by
  simp [membersBills]

theorem families_side_by_side_add (eps : ℝ) (L L' : List (Outs n)) :
    membersBills eps (L ++ L') = membersBills eps L + membersBills eps L' := by
  simp [membersBills]

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (m : Made)

theorem one_end (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) (e : Outs n) (w : List (RMove n))
    (p : Outs n) : membersBills eps [doneTo (holdsOf w ++ T e) p] = eps * twoEnded (phases p) (phases e) (ract w) := by
  rw [of_one_it_is_the_bill_less_half_the_whole, doneTo_append, what_reads_marked_at_the_end _ _ _ (hT e)]
  have h := the_score_counts_what_is_read_alike e (doneTo (holdsOf w) p)
  rw [a_run_does_what_its_matrix_does] at h
  have t : score (phases e) (ract w *ᵥ phases p) = twoEnded (phases p) (phases e) (ract w) := by
    rw [score_eq]; simp [twoEnded, dotProduct, Complex.re_sum]
  rw [← t, h]; ring

/-- **3. It is `eps` times the two-ended score of the families' numbers.** -/
theorem runScore_eq (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) (E : List (Outs n))
    (S : List (List (RMove n))) (P : List (Outs n)) :
    runScore eps T E S P = eps * twoEnded (famNum P) (famNum E) (runNum S) := by
  have z : membersBills eps ([] : List (Outs n)) = 0 := by simp [membersBills]
  have a : ∀ e w, membersBills eps (P.map fun p => doneTo (holdsOf w ++ T e) p) =
      eps * twoEnded (famNum P) (phases e) (ract w) := by
    intro e w
    induction P with
    | nil => simp [z, famNum, twoEnded_zero_in]
    | cons p P ih =>
        rw [List.map_cons, ← List.singleton_append, families_side_by_side_add, ih, one_end eps T hT, famNum_cons,
          twoEnded_add_in]; ring
  have b : ∀ e, membersBills eps (S.flatMap fun w => P.map fun p => doneTo (holdsOf w ++ T e) p) =
      eps * twoEnded (famNum P) (phases e) (runNum S) := by
    intro e
    induction S with
    | nil => simp [z, runNum]
    | cons w S ih =>
        rw [List.flatMap_cons, families_side_by_side_add, a, ih, show runNum (w :: S) = ract w + runNum S from rfl,
          map_add]; ring
  unfold runScore endsOf
  induction E with
  | nil => simp [z, famNum, twoEnded_zero_out]
  | cons e E ih => rw [List.flatMap_cons, families_side_by_side_add, b, ih, famNum_cons, twoEnded_add_out]; ring

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open scoped TensorProduct ComplexOrder

variable {k n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
theorem ownScore_eq (S : Branch n) (P : List (Outs n)) :
    ownScore eps T S P = eps * twoEnded (famNum P) (famNum P) ((runNum S)ᴴ * runNum S) := by
  rw [ownScore, runScore_eq eps T hT, endsAfter_num]
  congr 1
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

include heps hT in
/-- **11. What it returns is the trace of what it makes,** and the state's reading of its effect. -/
theorem what_an_event_returns (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (P : Prep n) :
    returnedBy eps T N L E P.1 = (actOf N L E (density P)).trace.re ∧ returnedBy eps T N L E P.1 = stateOf P (backOf N L E) := by
  have pos := size_pos P
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have num : (E.map fun S => ownScore eps T S P.1).sum = eps * twoEnded (famNum P.1) (famNum P.1) (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
    induction E with
    | nil => simp
    | cons S E ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, ownScore_eq eps T hT, map_add]; ring
  have den : ownScore eps T (reference n L) P.1 = eps * (L ^ 2 * twoEnded (famNum P.1) (famNum P.1) 1) := by
    rw [ownScore_eq eps T hT, reference_num, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, map_smul, smul_eq_mul, star_trivial]
    ring
  have st : returnedBy eps T N L E P.1 = stateOf P (backOf N L E) := by
    rw [returnedBy, num, den, stateOf, backOf, Complex.coe_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  exact ⟨by rw [st, (density_facts P).2.2, the_trace_of_what_it_makes], st⟩

include heps hT in
/-- **12. The bills keep the account.** An event returns no more than was there, for every family of preparations, exactly
when its map keeps the trace of every positive readout from growing. It returns exactly what was there, for every family,
exactly when its map keeps every trace. -/
theorem the_bills_keep_the_account (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    ((∀ P : Prep n, returnedBy eps T N L E P.1 ≤ 1) ↔ (1 - backOf N L E).PosSemidef) ∧
      ((1 - backOf N L E).PosSemidef → ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf N L E Z).trace.re ≤ Z.trace.re) ∧
      ((∀ P : Prep n, returnedBy eps T N L E P.1 = 1) ↔ backOf N L E = 1) ∧
      (backOf N L E = 1 ↔ ∀ Z, (actOf N L E Z).trace = Z.trace) := by
  have one : ∀ P : Prep n, stateOf P 1 = 1 := fun P => by
    rw [stateOf, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ (size_pos P).ne']
  have adj := backOf_adj N L E
  have ret := fun P => (what_an_event_returns eps heps T hT N L hN hL E P).2
  have less : (∀ P : Prep n, returnedBy eps T N L E P.1 ≤ 1) ↔ (1 - backOf N L E).PosSemidef := by
    rw [preparations_determine_the_order _ (by rw [conjTranspose_sub, conjTranspose_one, adj])]
    refine forall_congr' fun P => ?_
    rw [ret, map_sub, one, sub_nonneg]
  refine ⟨less, fun h Z hZ => ?_, ⟨fun h => ?_, fun h P => by rw [ret, h, one]⟩, ⟨fun h Z => by rw [the_trace_of_what_it_makes, h, mul_one], fun h => ?_⟩⟩
  · obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products hZ
    have : 0 ≤ (Z * (1 - backOf N L E)).trace.re := by
      rw [hv, Finset.sum_mul, trace_sum, Complex.re_sum]
      exact Finset.sum_nonneg fun α _ => by
        rw [trace_against]; exact (Complex.le_def.1 (h.dotProduct_mulVec_nonneg _)).1
    rw [the_trace_of_what_it_makes]
    rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at this
    linarith
  · have a := less.1 fun P => (h P).le
    have b : (-(1 - backOf N L E)).PosSemidef := by
      rw [preparations_determine_the_order _ (by rw [conjTranspose_neg, conjTranspose_sub, conjTranspose_one, adj])]
      intro P
      rw [map_neg, map_sub, one, ← ret, h P]; simp
    exact (sub_eq_zero.1 (nought_from_both_sides a b)).symm
  · ext i j
    have := h (single j i 1)
    rw [the_trace_of_what_it_makes, trace_single_mul, one_smul] at this
    rw [this, trace, one_apply]
    by_cases e : i = j
    · subst e; simp
    · rw [if_neg e]; refine Finset.sum_eq_zero fun x _ => ?_
      rw [diag_apply, single_apply]
      exact if_neg fun c => e (c.2.trans c.1.symm)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

theorem share_of_one_family (N L : ℕ) (E : Event n) (P : List (Outs n)) : share eps T N L E [P] = returnedBy eps T N L E P := by
  simp [share, paid, returnedBy]

include hT in
theorem paid_eq (S : Branch n) (F : List (List (Outs n))) : paid eps T S F = eps * (outerOf F * ((runNum S)ᴴ * runNum S)).trace.re := by
  induction F with
  | nil => simp [paid, outerOf]
  | cons P F ih =>
      rw [paid, List.map_cons, List.sum_cons, ← paid, ih, ownScore_eq eps T hT, outerOf_cons, add_mul, trace_add, Complex.add_re, trace_against]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; ring

include heps hT in
/-- **1. The share is the trace rule:** the trace of the state's matrix times the event's effect, and the trace of what the
event makes of the state's matrix. -/
theorem the_share_is_a_trace (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (F : Kept n) :
    share eps T N L E F.1 = (rho F.1 * backOf N L E).trace.re ∧ share eps T N L E F.1 = (actOf N L E (rho F.1)).trace.re := by
  have big := outerOf_big F.2
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have num : (E.map fun S => paid eps T S F.1).sum = eps * (outerOf F.1 * (E.map fun S => (runNum S)ᴴ * runNum S).sum).trace.re := by
    induction E with
    | nil => simp
    | cons S E ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, paid_eq eps T hT, mul_add, trace_add, Complex.add_re]; ring
  have den : paid eps T (reference n L) F.1 = eps * (L ^ 2 * (outerOf F.1).trace.re) := by
    rw [paid_eq eps T hT, reference_num, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, mul_smul_comm, trace_smul, mul_one,
      Complex.smul_re, star_trivial, smul_eq_mul]; ring
  have st : share eps T N L E F.1 = (rho F.1 * backOf N L E).trace.re := by
    rw [share, num, den, rho, backOf, smul_mul_smul_comm, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    field_simp
  exact ⟨st, by rw [st, the_trace_of_what_it_makes]⟩

include heps hT in
theorem share_nonneg (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (F : Kept n) : 0 ≤ share eps T N L E F.1 := by
  rw [(the_share_is_a_trace eps heps T hT N L hN hL E F).1]; exact trace_of_two_positive (rho_pos _) (backOf_pos N L E)

include heps hT in
/-- **2. The bills say when an event is a question, and when it is a change.** -/
theorem the_bills_say (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    ((∀ F : Kept n, share eps T N L E F.1 ≤ 1) ↔ (1 - backOf N L E).PosSemidef) ∧ ((∀ F : Kept n, share eps T N L E F.1 = 1) ↔ backOf N L E = 1) := by
  have acc := the_bills_keep_the_account eps heps T hT N L hN hL E
  have sh := fun F => (the_share_is_a_trace eps heps T hT N L hN hL E F).1
  refine ⟨⟨fun h => acc.1.1 fun P => ?_, fun h F => ?_⟩, ⟨fun h => acc.2.2.1.1 fun P => ?_, fun h F => ?_⟩⟩
  · rw [← share_of_one_family]; exact h (alone P)
  · have := trace_of_two_positive (rho_pos F.1) h
    rw [mul_sub, mul_one, trace_sub, Complex.sub_re, rho_trace F, Complex.one_re] at this
    rw [sh]; linarith
  · rw [← share_of_one_family]; exact h (alone P)
  · rw [sh, h, mul_one, rho_trace F, Complex.one_re]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include heps hT in
/-- **2. It is the state's reading of the runs' effect,** a number between nought and one. -/
theorem what_is_returned_is_the_states_reading (P : Prep n) (S : List (List (RMove n))) (hS : S ≠ []) :
    returned eps T P.1 S = stateOf P (effectOf S) ∧ 0 ≤ returned eps T P.1 S ∧ returned eps T P.1 S ≤ 1 := by
  have hs := size_pos P
  have hl : (S.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.2 hS).ne'
  have e : returned eps T P.1 S = stateOf P (effectOf S) := by
    unfold returned stateOf effectOf
    rw [runScore_eq eps T hT, runScore_eq eps T hT, show runNum [[]] = (1 : Matrix (Fin n) (Fin n) ℂ) by simp [runNum, ract]]
    rw [LinearMap.smul_apply, map_add, map_smul, map_smul, map_add, twoEnded_adj]
    simp only [smul_eq_mul]
    field_simp
    ring
  have pos : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOf P A := fun A hA => by
    have := (Complex.le_def.1 (hA.dotProduct_mulVec_nonneg (famNum P.1))).1
    exact mul_nonneg (inv_nonneg.2 hs.le) (by simpa [twoEnded] using this)
  have b := effectOf_is_between S hS
  have one : stateOf P 1 = 1 := by simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hs.ne'
  refine ⟨e, e ▸ pos _ b.1, ?_⟩
  have := pos _ b.2
  rw [map_sub, one] at this
  rw [e]; linarith

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include heps hT in
/-- **4. The certain effect.** Doing nothing returns one on every family of preparations; its effect is the unit; and the
unit is the only self-adjoint class that every state reads as one. Any closed run may come before it: a run's walk back,
the unit, and the run come to the unit. -/
theorem the_certain_effect :
    effectOf [([] : List (RMove n))] = 1 ∧ (∀ P : Prep n, returned eps T P.1 [[]] = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ w : List (RMove n), (ract w)ᴴ * 1 * ract w = 1 := by
  have u : effectOf [([] : List (RMove n))] = 1 := by
    rw [effectOf_one, effect, show ract ([] : List (RMove n)) = 1 from rfl, conjTranspose_one]; module
  have one : ∀ P : Prep n, stateOf P 1 = 1 := fun P => by
    simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
  refine ⟨u, fun P => ?_, fun E hE h => ?_, fun w => by rw [Matrix.mul_one, ract_unitary]⟩
  · rw [(what_is_returned_is_the_states_reading eps heps T hT P _ (by simp)).1, u, one]
  · have z : ∀ P : List (Outs n), twoEnded (famNum P) (famNum P) (E - 1) = 0 := by
      intro P
      by_cases hP : famNum P = 0
      · rw [hP, twoEnded_zero_in]
      · have a := h ⟨P, hP⟩
        have b := one ⟨P, hP⟩
        have hs := size_pos ⟨P, hP⟩
        simp only [stateOf, LinearMap.smul_apply, smul_eq_mul] at a
        rw [map_sub, sub_eq_zero]
        field_simp at a
        exact a
    have sa : (E - 1)ᴴ = E - 1 := by rw [conjTranspose_sub, hE, conjTranspose_one]
    have cross : ∀ x y : Fin n → ℂ, twoEnded x y (E - 1) = twoEnded y x (E - 1) := by
      intro x y
      have : star y ⬝ᵥ ((E - 1) *ᵥ x) = star (star x ⬝ᵥ ((E - 1) *ᵥ y)) := by
        conv_lhs => rw [← sa]
        rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, dotProduct_comm]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [this]; simp
    rw [← sub_eq_zero]
    refine the_scores_tell_maps_apart _ _ fun a p => ?_
    have s := z ([p] ++ [a])
    have zp := z [p]
    have za := z [a]
    rw [famNum_append, twoEnded_add_in, twoEnded_add_out, twoEnded_add_out, zp, za, cross (famNum [a])] at s
    simp only [show ∀ o : Outs n, famNum [o] = phases o from fun o => by simp [famNum]] at s
    rw [map_zero]; linarith

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.SaidInBills

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K2OnTheOccupant APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include heps hT in
/-- **1. The two-ended score is a bill, and nothing more.** Between any family of preparations and any family of tests it is the one
reading of matrices that adds and that gives, on every family of runs, what the completed runs pay, over epsilon. -/
theorem the_two_ended_score_is_a_bill_and_nothing_more (E P : List (Outs n)) :
    (∀ S : List (List (RMove n)), twoEnded (famNum P) (famNum E) (runNum S) = runScore eps T E S P / eps) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ, (∀ S : List (List (RMove n)), g (runNum S) = runScore eps T E S P / eps) →
        g = twoEnded (famNum P) (famNum E) := by
  have h : ∀ S : List (List (RMove n)), twoEnded (famNum P) (famNum E) (runNum S) = runScore eps T E S P / eps := fun S => by
    rw [runScore_eq eps T hT, mul_div_cancel_left₀ _ heps.ne']
  exact ⟨h, fun g hg => told_by_the_runs _ _ fun w => by rw [← of_one_run, hg, h]⟩

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **3. The common phase, at every angle.** Turn ring 0 by `z₀`, against `L₀`, and the rings read by `z`, against `L`. Every
completed score, two-ended or not, of every family of tests and runs on every family of preparations, is what `L₀ L` copies
of doing nothing give, exactly when `z = z₀`. So what no completed record sees is the common turn, whole and alone; and a
test made against ring 0 sees the relative turn, which is the paper's `S¹ × S¹` split into common and relative. -/
theorem what_no_completed_score_sees_is_the_common_turn (hn : 1 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (L₀ L : ℕ) (hL₀ : 1 ≤ L₀) (hL : 1 ≤ L) (z₀ z : ℂ) (h₀ : ‖z₀‖ = 1) (h : ‖z‖ = 1) (A B : List ℕ)
    (hA : knockNum A = L₀ * z₀) (hB : knockNum B = L * z) :
    (∀ (P : List (Outs (n + 1))) (E : List (Outs n)) (S : List (List (RMove n))),
      runScore eps T E S ((bothTurned A B P).map readAgainst) = runScore eps T E S (times (L₀ * L) (P.map readAgainst))) ↔ z = z₀ := by
  have num : ∀ P : List (Outs (n + 1)), famNum ((bothTurned A B P).map readAgainst) = ((L₀ * L : ℝ) : ℂ) • (star z₀ * z) • famNum (P.map readAgainst) := by
    intro P
    rw [the_reading_keeps_the_relative_turn, hA, hB, smul_smul]; congr 1
    rw [star_mul', show star (L₀ : ℂ) = L₀ by simp]; push_cast; ring
  have z0 := size_one_inv z₀ h₀
  constructor
  · intro a
    have k := a [fun _ => false] [fun _ => false] [[]]
    rw [runScore_eq eps T hT, runScore_eq eps T hT, num, times_num] at k
    have rd : famNum ([(fun _ => false : Outs (n + 1))].map readAgainst) = fun _ => 1 := by
      funext r
      rw [List.map_cons, List.map_nil, show famNum [readAgainst (fun _ => false : Outs (n + 1))] = phases (readAgainst fun _ => false) by simp [famNum], read_against]
      simp [phases, ph]
    have nd : famNum [(fun _ => false : Outs n)] = fun _ => 1 := by funext r; simp [famNum, phases, ph]
    rw [rd, nd, show runNum [([] : List (RMove n))] = 1 by simp [runNum, ract]] at k
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Pi.star_apply, star_one, one_mul, Pi.smul_apply, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.real_smul] at k
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have p0 : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
    have p1 : (0 : ℝ) < L := by exact_mod_cast hL
    have re1 : (star z₀ * z).re = 1 := by
      have k2 := mul_left_cancel₀ heps.ne' k
      rw [show (n : ℂ) * (((L₀ * L : ℝ) : ℂ) * (star z₀ * z)) = ((n * (L₀ * L) : ℝ) : ℂ) * (star z₀ * z) by push_cast; ring, Complex.re_ofReal_mul] at k2
      have k3 : ((n : ℂ) * (((L₀ * L : ℕ) : ℝ) : ℂ)).re = n * (L₀ * L) := by push_cast; simp
      rw [k3] at k2
      exact mul_left_cancel₀ (by positivity : (n * (L₀ * L) : ℝ) ≠ 0) (by rw [k2, mul_one])
    have im0 : (star z₀ * z).im = 0 := by
      have : Complex.normSq (star z₀ * z) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, h₀, h]; norm_num
      rw [Complex.normSq_apply, re1] at this; nlinarith
    have e : star z₀ * z = 1 := Complex.ext (by rw [re1, Complex.one_re]) (by rw [im0, Complex.one_im])
    calc z = (star z₀ * z₀) * z := by rw [z0, one_mul]
      _ = z₀ * (star z₀ * z) := by ring
      _ = z₀ := by rw [e, mul_one]
  · rintro rfl P E S
    have same : ∀ v : Fin n → ℂ, ((L₀ * L : ℝ) : ℂ) • v = ((L₀ * L : ℕ) : ℝ) • v := fun v => by ext r; simp
    rw [runScore_eq eps T hT, runScore_eq eps T hT, num, times_num, z0, one_smul, same]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

include heps hT in
/-- **2. Two families of closed runs are strongly equivalent exactly when single tests on single preparations score them
alike,** and exactly when their numbers are the same. -/
theorem strongly_equivalent_exactly_when_scored_alike (S S' : List (List (RMove n))) :
    (StrongEq eps T S S' ↔ ∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p]) ∧
      (StrongEq eps T S S' ↔ runNum S = runNum S') := by
  have one : ∀ o : Outs n, famNum [o] = phases o := fun o => by simp [famNum]
  have back : (∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p]) → runNum S = runNum S' := by
    intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have := h e p
    rw [runScore_eq eps T hT, runScore_eq eps T hT, one, one] at this
    exact mul_left_cancel₀ heps.ne' this
  have on : runNum S = runNum S' → StrongEq eps T S S' := by
    intro h V Un E P
    rw [runScore_eq eps T hT, runScore_eq eps T hT, runNum_through, runNum_through, h]
  have down : StrongEq eps T S S' → ∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p] := by
    intro h e p
    have := h [[]] [[]] [e] [p]
    simpa [through] using this
  exact ⟨⟨down, fun h => on (back h)⟩, fun h => back (down h), on⟩

include heps hT in
/-- **3. It is a strong congruence:** kept by any closed prefix and suffix, and by drawing families side by side. -/
theorem strong_equivalence_is_a_congruence (S S' : List (List (RMove n))) (h : StrongEq eps T S S') :
    (∀ V Un, StrongEq eps T (through V S Un) (through V S' Un)) ∧
      ∀ R R', StrongEq eps T R R' → StrongEq eps T (S ++ R) (S' ++ R') := by
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike eps heps T hT A B).2
  refine ⟨fun V Un => (k _ _).2 ?_, fun R R' hR => (k _ _).2 ?_⟩
  · rw [runNum_through, runNum_through, (k _ _).1 h]
  · rw [runNum_append, runNum_append, (k _ _).1 h, (k _ _).1 hR]

variable (m : Made)

include heps hT in
/-- **5. Totality for families.** Two families of closed runs score alike exactly when, on every family of preparations,
their ends have the same oriented multiplicities: all that a record of a family that keeps no record of its members reads. -/
theorem completed_record_totality_of_families (S S' : List (List (RMove n))) :
    (∀ e p, runScore eps T [e] S [p] = runScore eps T [e] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i := by
  have k := strongly_equivalent_exactly_when_scored_alike eps heps T hT S S'
  rw [← k.1, k.2]
  constructor
  · intro h P; rw [same_counts_iff_same_number, endsAfter_num, endsAfter_num, h]
  · intro h
    refine the_scores_tell_maps_apart _ _ fun e p => ?_
    have := (same_counts_iff_same_number _ _).1 (h [p])
    rw [endsAfter_num, endsAfter_num, show famNum [p] = phases p by simp [famNum]] at this
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, this]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

include heps hT in
/-- **6. Linear score separation.** With families drawn side by side, what every completed score reads as nought is
exactly what strong equivalence makes nought: no formal sum of runs is null to the scores and not to the contexts. -/
theorem linear_score_separation (X : Formal n) : X ∈ nullCont eps T ↔ X ∈ nullScore eps := by
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike eps heps T hT A B).2
  rw [nullScore_iff eps heps]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem X h => obtain ⟨S, S', h, rfl⟩ := h; rw [map_sub, mat_fam, mat_fam, (k _ _).1 h, sub_self]
    | zero => simp
    | add X Y _ _ hX hY => rw [map_add, hX, hY, add_zero]
    | smul r X _ hX => rw [map_smul, hX, smul_zero]
  · intro h
    obtain ⟨R, matR, inR⟩ := every_doubled_map_is_a_formal_sums (n := n)
    have null : ∀ Y ∈ famDiff n, mat n Y = 0 → Y ∈ nullCont eps T := by
      rintro _ ⟨S, S', rfl⟩ h
      refine Submodule.subset_span ⟨S, S', (k _ _).2 ?_, rfl⟩
      rwa [map_sub, mat_fam, mat_fam, sub_eq_zero] at h
    have one : ∀ w : List (RMove n), (2 : ℝ) • run w - R (ract w) ∈ nullCont eps T := by
      intro w
      refine null _ ((famDiff n).sub_mem ?_ ?_) ?_
      · exact ⟨[w, w], [], by rw [two_smul]; simp [fam]⟩
      · rw [← ractZ_map]; exact inR _
      · rw [map_sub, matR, map_smul, mat_run, sub_self]
    have all : ∀ Y : Formal n, (2 : ℝ) • Y - R (mat n Y) ∈ nullCont eps T := by
      intro Y
      induction every_formal_sum_is_of_runs Y using Submodule.span_induction with
      | mem Y h => obtain ⟨w, rfl⟩ := h; rw [mat_run]; exact one w
      | zero => simp
      | add Y Z _ _ hY hZ =>
          have := Submodule.add_mem _ hY hZ
          convert this using 1
          rw [map_add, map_add, smul_add]; abel
      | smul r Y _ hY =>
          have := Submodule.smul_mem _ r hY
          convert this using 1
          rw [map_smul, map_smul, smul_sub, smul_comm]
    have := all X
    rw [h, map_zero, sub_zero] at this
    have h2 := Submodule.smul_mem _ (1 / 2 : ℝ) this
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h2

include heps hT in
/-- **9. The closed-readout quotient is all the `n` by `n` complex matrices.** The matrix of a formal sum is onto, takes
composition to product, doing nothing to the unit and walking back to the adjoint, and its null elements are exactly the
readout-null ones. Every algebra map that is nought on them passes through it in one way, so it is Paper 5's quotient;
and so does every completed score. -/
theorem the_closed_readout_quotient :
    Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont eps T) ∧
      (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ) ∧
      (∀ (B : Type) [Ring B] [Algebra ℝ B] (f : Formal n →ₐ[ℝ] B), (∀ X ∈ nullCont eps T, f X = 0) →
        ∃! g : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] B, ∀ X, g (mat n X) = f X) ∧
      ∀ e p : Outs n, ∃! g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ, ∀ S, g (runNum S) = runScore eps T [e] S [p] := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  refine ⟨mat_onto, fun X => (k X).symm, the_adjoint_is_the_walk_back, ?_, fun e p => ?_⟩
  · intro B _ _ f hf
    have same : ∀ X Y, mat n X = mat n Y → f X = f Y := fun X Y h => by
      rw [← sub_eq_zero, ← map_sub]; exact hf _ ((k _).2 (by rw [map_sub, h, sub_self]))
    choose s hs using mat_onto (n := n)
    let g : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] B :=
      { toFun := fun M => f (s M)
        map_one' := (same _ 1 (by rw [hs, map_one])).trans (map_one f)
        map_mul' := fun M N => (same _ (s M * s N) (by rw [hs, map_mul, hs, hs])).trans (map_mul f _ _)
        map_zero' := (same _ 0 (by rw [hs, map_zero])).trans (map_zero f)
        map_add' := fun M N => (same _ (s M + s N) (by rw [hs, map_add, hs, hs])).trans (map_add f _ _)
        commutes' := fun r => (same _ (algebraMap ℝ _ r) (by rw [hs, AlgHom.commutes])).trans (f.commutes r) }
    refine ⟨g, fun X => same _ _ (hs _), fun g' h' => ?_⟩
    refine AlgHom.ext fun M => ?_
    obtain ⟨X, rfl⟩ := mat_onto M
    rw [h']; exact (same _ _ (hs _)).symm
  · refine ⟨eps • twoEnded (phases p) (phases e), fun S => ?_, fun g' h' => ?_⟩
    · rw [runScore_eq eps T hT]; simp [famNum]
    · refine LinearMap.ext fun M => ?_
      obtain ⟨X, rfl⟩ := mat_onto M
      induction every_formal_sum_is_of_runs X using Submodule.span_induction with
      | mem Y h =>
          obtain ⟨w, rfl⟩ := h
          have := h' [w]
          rw [runScore_eq eps T hT] at this
          rw [mat_run]
          simpa [runNum, famNum] using this
      | zero => simp
      | add Y Z _ _ hY hZ => simp only [map_add, hY, hZ]
      | smul r Y _ hY => simp only [map_smul, hY]

end APFBuilder.AddedUp

end
