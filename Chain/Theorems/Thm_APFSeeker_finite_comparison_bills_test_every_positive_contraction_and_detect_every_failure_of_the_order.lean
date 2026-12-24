/-
name: APFSeeker_finite_comparison_bills_test_every_positive_contraction_and_detect_every_failure_of_the_order
title: Finite comparison bills test every positive contraction, and detect every failure of the order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The table uses attained prices. Any represented matrix has an account. Its order and effect bounds are equivalent to inequalities and symmetry on finite lists.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_finite_families_decide_the_order_and_bounds_of_every_matrix_on_the_listed_rings
import Theorems.Thm_APFSeeker_every_matrix_has_an_account_of_whole_comparison_prices_and_every_entry_has_a_paying_word

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

open scoped ComplexOrder
variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC hd

theorem price_order (j : Rd n) (L : List (ℝ × List (RMove n))) :
    (accountMap L).PosSemidef ↔
      (∀ P E, account m δ C L P E = account m δ C L E P) ∧
      ∀ P, 0 ≤ account m δ C L P P := by
  have pos : 0 < (δ:ℝ) := by exact_mod_cast hd
  rw [order_test j]
  simp only [valuation m δ C hC hd j, mul_right_inj' pos.ne',
    mul_nonneg_iff_of_pos_left pos, state]

theorem price_effect (j : Rd n) (L : List (ℝ × List (RMove n))) :
    (accountMap L).PosSemidef ∧ (1 - accountMap L).PosSemidef ↔
      (∀ P E, account m δ C L P E = account m δ C L E P) ∧
      ∀ P, 0 ≤ account m δ C L P P ∧ account m δ C L P P ≤ readings m δ C P P [] := by
  have pos : 0 < (δ:ℝ) := by exact_mod_cast hd
  rw [bounds_test j]
  simp only [valuation m δ C hC hd j, table m δ C hC hd j, mul_right_inj' pos.ne',
    mul_nonneg_iff_of_pos_left pos, mul_le_mul_iff_right₀ pos, state, ract]

/-- A failure of the effect bounds has a finite witness. The final test is the
empty run on the very same pair of lists, charged independently. -/
theorem detects_failure (j : Rd n) (L : List (ℝ × List (RMove n)))
    (bad : ¬ ((accountMap L).PosSemidef ∧ (1 - accountMap L).PosSemidef)) :
    (∃ P E, account m δ C L P E ≠ account m δ C L E P) ∨
    (∃ P, account m δ C L P P < 0) ∨
    (∃ P, readings m δ C P P [] < account m δ C L P P) := by
  by_contra! h
  exact bad ((price_effect m δ C hC hd j L).mpr
    ⟨h.1, fun P => ⟨h.2.1 P, h.2.2 P⟩⟩)

theorem every_matrix (j : Rd n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ L, accountMap L = A ∧
      (A.PosSemidef ↔
        (∀ P E, account m δ C L P E = account m δ C L E P) ∧
        ∀ P, 0 ≤ account m δ C L P P) ∧
      (A.PosSemidef ∧ (1 - A).PosSemidef ↔
        (∀ P E, account m δ C L P E = account m δ C L E P) ∧
        ∀ P, 0 ≤ account m δ C L P P ∧ account m δ C L P P ≤ readings m δ C P P []) := by
  obtain ⟨L,rfl⟩ := represents A
  exact ⟨L,rfl,price_order m δ C hC hd j L,price_effect m δ C hC hd j L⟩

end Seeker.Bill369
