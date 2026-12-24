/-
name: APFSib_At_any_numbers_at_all_the_two_ended_score_is_the_only_reading_real_linear_at_both_ends_and_between_them_that_is_the_bill_of_every_family_of_runs
title: At any numbers at all the two ended score is the only reading real linear at both ends and between them that is the bill of every family of runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 some_family_is_on_one_ring_alone, told_by_the_families, at_any_numbers_it_is_the_bills_and_no_more. The eight theorems of the file of 18:22 are at row 5440 and are not repeated.
note: It fixes the score, and not that the carrier is the raw form. Call 8 and records 165 and 193 stay in the count (Auditor 309). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_The_two_ended_score_is_what_completed_runs_pay_and_the_only_additive_reading_of_matrices_that_says_so_and_the_words_of_K2_and_K3_and_K5_that_carry_it_are_bills
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings

set_option autoImplicit false

namespace APFSib.SaidInBills

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K2OnTheOccupant APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

/-- Four readings of the rings, all marked but ring `r`, and all marked: two families whose number is on ring `r` alone. -/
theorem some_family_is_on_one_ring_alone (r : Fin n) :
    (∃ P : List (Outs n), famNum P = Pi.single r (-2 : ℂ)) ∧ ∃ P : List (Outs n), famNum P = Pi.single r (2 * Complex.I : ℂ) := by
  classical
  have two : ∀ a b : Outs n, famNum [a, b] = phases a + phases b := fun a b => by simp [famNum]
  constructor
  · refine ⟨[fun _ => true, fun p => decide (p.1 = r)], ?_⟩
    rw [two]; funext k
    by_cases h : k = r
    · subst h; simp [phases, ph]; norm_num
    · simp [phases, ph, h]
  · refine ⟨[fun p => !p.2, fun p => if p.1 = r then !p.2 else p.2], ?_⟩
    rw [two]; funext k
    by_cases h : k = r
    · subst h; simp [phases, ph]; ring
    · simp [phases, ph, h]

/-- So the families' numbers reach every number, by real multiples and sums. -/
theorem told_by_the_families (g g' : (Fin n → ℂ) →ₗ[ℝ] ℝ) (h : ∀ P : List (Outs n), g (famNum P) = g' (famNum P)) : g = g' := by
  classical
  refine LinearMap.ext fun x => ?_
  have hx : x = ∑ r, ((-(x r).re / 2) • (Pi.single r (-2 : ℂ) : Fin n → ℂ) + ((x r).im / 2) • (Pi.single r (2 * Complex.I) : Fin n → ℂ)) := by
    funext k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k (fun r _ hr => by simp [Pi.single_eq_of_ne (Ne.symm hr)]) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [Pi.single_eq_same]
    apply Complex.ext <;> simp
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨⟨P, hP⟩, Q, hQ⟩ := some_family_is_on_one_ring_alone r
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← hP, ← hQ, h, h]

include heps hT in
/-- **7. And on numbers that no family has,** the two-ended score is the one reading that adds at both ends and between, and is the bill on
every family. So wherever it is said, at any numbers at all, it says no more than the bills do. -/
theorem at_any_numbers_it_is_the_bills_and_no_more
    (β : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (h : ∀ (E P : List (Outs n)) (S : List (List (RMove n))), β (famNum P) (famNum E) (runNum S) = runScore eps T E S P / eps)
    (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : β x y M = twoEnded x y M := by
  have h1 : ∀ E P : List (Outs n), β (famNum P) (famNum E) = twoEnded (famNum P) (famNum E) := fun E P =>
    (the_two_ended_score_is_a_bill_and_nothing_more eps heps T hT E P).2 _ (h E P)
  let inn (y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => twoEnded x y M
      map_add' := fun a b => by simp [twoEnded, mulVec_add, dotProduct_add]
      map_smul' := fun c a => by simp [twoEnded, mulVec_smul, dotProduct_smul] }
  let out (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => twoEnded x y M
      map_add' := fun a b => by simp [twoEnded, star_add, add_dotProduct]
      map_smul' := fun c a => by simp [twoEnded, smul_dotProduct] }
  have h2 : ∀ (P : List (Outs n)) (y : Fin n → ℂ), β (famNum P) y M = twoEnded (famNum P) y M := fun P y => by
    have := told_by_the_families ((LinearMap.applyₗ M).comp (β (famNum P))) (out (famNum P) M) fun E => by
      show β (famNum P) (famNum E) M = twoEnded (famNum P) (famNum E) M; rw [h1]
    exact congrArg (fun f : (Fin n → ℂ) →ₗ[ℝ] ℝ => f y) this
  have := told_by_the_families ((LinearMap.applyₗ M).comp ((LinearMap.applyₗ y).comp β)) (inn y M) fun P => by
    show β (famNum P) y M = twoEnded (famNum P) y M; exact h2 P y
  exact congrArg (fun f : (Fin n → ℂ) →ₗ[ℝ] ℝ => f x) this

end APFSib.SaidInBills
