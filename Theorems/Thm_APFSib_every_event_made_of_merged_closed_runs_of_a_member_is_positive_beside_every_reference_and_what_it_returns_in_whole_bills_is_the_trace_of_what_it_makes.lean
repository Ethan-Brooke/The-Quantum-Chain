/-
name: APFSib_every_event_made_of_merged_closed_runs_of_a_member_is_positive_beside_every_reference_and_what_it_returns_in_whole_bills_is_the_trace_of_what_it_makes
title: Every event made of merged closed runs of a member is positive beside every reference, and what it returns in whole bills is the trace of what it makes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K5 on the rebuilt occupant, Closet 092e29669, 22 December 2026, on the author's word to him of 14:51, "Yes, let's close K5 next.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. an_event_carries_preparations_on: an event takes a family of preparations to the families of its ends, branch by branch.
 2. the_event_beside_a_reference: its own runs, done on the member at every ring of the reference, are the extension that leaves the reference as it is.
 3. every_event_is_completely_positive; no_event_is_the_mirror, for n at least 2.
 4. what_an_event_returns: its share of whole bills is the trace of what it makes of the state.
 5. the_bills_keep_the_account: it returns no more than was there on every preparation just when its effect is at most the unit, and then no trace grows. It
    returns just what was there on every preparation just when every trace is kept.
note: Sib: an event's share compares several runs, each with its own bill. Nothing here says how often an answer comes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFSib_BranchesOfMergedRunsEventsOfBranchesKeptApartTheirMapsAndWhatTheyReturnInWholeBills
import Theorems.Thm_APFSib_one_reference_of_the_members_own_size_decides_whether_a_map_is_positive_beside_every_reference_and_the_mirror_passes_alone_and_fails_beside_one
import Definitions.Def_APFSib_AMapOfAMemberExtendedBesideAReferenceItsCornerMatrixAndWhatItIsToBePositiveBesideEveryReference

set_option autoImplicit false

namespace APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open scoped TensorProduct ComplexOrder

variable {k n : ℕ}

theorem sum_apply_list (l : List (Maps n)) (X : Matrix (Fin n) (Fin n) ℂ) : l.sum X = (l.map fun Φ => Φ X).sum := by
  induction l with
  | nil => simp
  | cons Φ l ih => rw [List.sum_cons, LinearMap.add_apply, ih, List.map_cons, List.sum_cons]

theorem actOf_apply (N L : ℕ) (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) :
    actOf N L E X = ((1 / (N * L ^ 2) : ℝ) : ℂ) • (E.map fun S => runNum S * X * (runNum S)ᴴ).sum := by
  rw [actOf, LinearMap.smul_apply, sum_apply_list, List.map_map]; rfl

/-- **7. An event carries preparations on.** Its map takes the state of a family of preparations to that of the families of
their ends, branch by branch, each end a preparation again. -/
theorem an_event_carries_preparations_on (N L : ℕ) (E : Event n) (P : List (Outs n)) :
    actOf N L E (vecMulVec (famNum P) (star (famNum P))) = ((1 / (N * L ^ 2) : ℝ) : ℂ) •
      (E.map fun S => vecMulVec (famNum (endsAfter S P)) (star (famNum (endsAfter S P)))).sum := by
  rw [actOf_apply]
  congr 3
  funext S
  rw [endsAfter_num, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- **8. Local identity extension, by actual runs.** Run every run of the event on the member's own rings, at each of the
reference's. The map of that event of the whole context is the member's map extended by leaving the reference as it is. -/
theorem the_event_beside_a_reference (N L : ℕ) (E : Event n) :
    actOf N L (besideReference k E) = withReference k (actOf N L E) := by
  have l : ∀ E : Event n, ((besideReference k E).map fun S => conjBy (runNum S)).sum = withReference k (E.map fun S => conjBy (runNum S)).sum := by
    intro E
    induction E with
    | nil => simp [besideReference, withReference_zero]
    | cons S E ih =>
        rw [List.map_cons, List.sum_cons, withReference_add, ← ih, ← a_conjugation_extended, ← (runNum_lift (m := k) [] S).2]; rfl
  rw [actOf, actOf, withReference_smul, l]

/-- The reference's rows are kept apart: at each ring of the reference the member's copy ends where its own run takes it,
and nothing passes between. -/
theorem each_copy_is_run_by_itself (w : List (RMove n)) (q : Outs (k * n)) (j : Fin k) :
    rowAt (doneTo (holdsOf (secondRun k w)) q) j = doneTo (holdsOf w) (rowAt q j) := rows_run w q j

/-- **9. Every event is completely positive,** a sum of conjugations by its branches' own numbers. -/
theorem every_event_is_completely_positive (N L : ℕ) (E : Event n) : IsSumOfConjugations (actOf N L E) ∧ CompletelyPositive (actOf N L E) := by
  have c0 : (0 : ℝ) ≤ 1 / (N * L ^ 2) := by positivity
  have s : IsSumOfConjugations (actOf N L E) := by
    refine ⟨E.length, fun i => ((Real.sqrt (1 / (N * L ^ 2)) : ℝ) : ℂ) • runNum (E.get i), LinearMap.ext fun X => ?_⟩
    rw [actOf_apply, LinearMap.sum_apply, ← List.sum_ofFn]
    have : (List.ofFn fun i => conjBy (((Real.sqrt (1 / (N * L ^ 2)) : ℝ) : ℂ) • runNum (E.get i)) X) =
        E.map fun S => ((1 / (N * L ^ 2) : ℝ) : ℂ) • (runNum S * X * (runNum S)ᴴ) := by
      conv_rhs => rw [← List.ofFn_get E, List.map_ofFn]
      congr 1; funext i
      rw [conjBy_apply, conjTranspose_smul, Function.comp_apply, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt c0]
    rw [this, List.smul_sum, List.map_map]; rfl
  exact ⟨s, a_sum_of_conjugations_is_completely_positive _ s⟩

/-- **10. No event reads a member in the mirror.** With two rings or more, nothing the fragment does to a member turns it the
other way round. -/
theorem no_event_is_the_mirror (hn : 2 ≤ n) (N L : ℕ) (E : Event n) : actOf N L E ≠ transposed n := fun h =>
  (the_mirror_fails_beside_a_reference hn).2.2.2 (h ▸ (every_event_is_completely_positive N L E).2)

theorem the_trace_of_what_it_makes (N L : ℕ) (E : Event n) (X : Matrix (Fin n) (Fin n) ℂ) :
    (actOf N L E X).trace = (X * backOf N L E).trace := by
  rw [actOf_apply, backOf, trace_smul, mul_smul_comm, trace_smul]
  congr 1
  induction E with
  | nil => simp
  | cons S E ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, trace_add, mul_add, trace_add, ih, ← mul_assoc]
      congr 1
      rw [trace_mul_comm, ← mul_assoc, trace_mul_comm, mul_assoc]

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

theorem backOf_adj (N L : ℕ) (E : Event n) : (backOf N L E)ᴴ = backOf N L E := by
  have l : ∀ E : Event n, ((E.map fun S => (runNum S)ᴴ * runNum S).sum)ᴴ = (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
    intro E
    induction E with
    | nil => simp
    | cons S E ih => rw [List.map_cons, List.sum_cons, conjTranspose_add, ih, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [backOf, conjTranspose_smul, l, Complex.star_def, Complex.conj_ofReal]

theorem nought_from_both_sides {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) (h' : (-A).PosSemidef) : A = 0 := by
  have t : ∀ y : Fin n → ℂ, star y ⬝ᵥ (A *ᵥ y) = 0 := fun y => by
    have a := h.dotProduct_mulVec_nonneg y
    have b := h'.dotProduct_mulVec_nonneg y
    rw [neg_mulVec, dotProduct_neg] at b
    exact le_antisymm (neg_nonneg.1 b) a
  obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products h
  have z : ∀ α, v α = 0 := fun α => by
    have e := t (v α)
    rw [hv, sum_mulVec, dotProduct_sum] at e
    have each : ∀ β, star (v α) ⬝ᵥ (vecMulVec (v β) (star (v β)) *ᵥ v α) = star (star (v β) ⬝ᵥ v α) * (star (v β) ⬝ᵥ v α) := fun β => by
      rw [vecMulVec_mulVec, dotProduct_smul, star_dotProduct (v α) (v β), op_smul_eq_mul]
    simp only [each] at e
    have := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => star_mul_self_nonneg (star (v β) ⬝ᵥ v α)).1 e α (Finset.mem_univ _)
    have := mul_self_eq_zero.1 ((star_dotProduct (v α) (v α)).symm ▸ this)
    exact dotProduct_star_self_eq_zero.1 this
  rw [hv]; simp [z]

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

end APFSib.K5OnTheOccupant
