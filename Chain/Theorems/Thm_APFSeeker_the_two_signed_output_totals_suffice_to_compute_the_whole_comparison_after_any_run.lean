/-
name: APFSeeker_the_two_signed_output_totals_suffice_to_compute_the_whole_comparison_after_any_run
title: The two signed output totals suffice to compute the whole comparison after any run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Moving the gates and then pairing signed counts computes the table of actual bills before any limit.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_a_single_match_prices_the_two_references_and_each_bill_in_the_comparison_is_attained

set_option autoImplicit false

namespace Seeker.Bill370
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

variable {n : ℕ}

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

theorem invert_signs (P : List (Outs n)) (i : Rd n) :
    signs (famNum P) i = (oriented P i : ℝ) := by
  rw [← coordinates P]
  obtain ⟨k,b⟩ := i
  cases b <;> simp [signs,asNumber] <;> ring

theorem scale_signs (x : Fin n → ℂ) (r : ℝ) (i : Rd n) :
    signs (r • x) i = r * signs x i := by
  unfold signs
  split <;> simp <;> ring

theorem scale_tally (w : List (RMove n)) (x y : Fin n → ℂ) (r s : ℝ) :
    tally w (r • x) (s • y) = r * s * tally w x y := by
  unfold tally
  rw [mulVec_smul, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [scale_signs, scale_signs]
  ring

include hC

theorem by_gates (P : List (Outs n)) (e : Outs n) (w : List (RMove n)) :
    (P.map fun p => paidMax m δ C p w e - (δ : ℝ) * n).sum =
      (δ : ℝ) / 2 * ∑ i : Rd n,
        (if e i then signs (ract w *ᵥ famNum P) i else -signs (ract w *ᵥ famNum P) i) := by
  rw [← runs_of_a_family]
  simp_rw [invert_signs]
  rw [← table_signed]
  simp only [tab,List.map_map,Function.comp_def,paid_eq m δ C hC,calibration_eq]
  rfl

theorem by_counts (P E : List (Outs n)) (w : List (RMove n)) :
    readings m δ C P E w = (δ : ℝ) * tally w (famNum P) (famNum E) := by
  have eq : readings m δ C P E w = (δ : ℝ) / 2 *
      ∑ i, signs (ract w *ᵥ famNum P) i * (oriented E i : ℝ) := by
    induction E with
    | nil => simp [readings,oriented]
    | cons e E ih =>
      change (P.map fun p => paidMax m δ C p w e - (δ : ℝ) * n).sum + readings m δ C P E w = _
      rw [by_gates m δ C hC, ih, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have h : oriented (e :: E) i = (if e i then 1 else -1) + oriented E i := rfl
      rw [h]
      cases hi : e i <;> simp <;> ring
  rw [eq, tally]
  simp_rw [invert_signs]
  ring

include hd

theorem normalized (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    compareAt m δ C j w p e = tally w (point m δ C j p) (point m δ C j e) := by
  rw [compareAt, by_counts m δ C hC, meter m δ C hC,
    at_price m δ C hC hd, at_price m δ C hC hd, scale_tally]
  have h1 : (δ : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (p.2.val : ℝ) ≠ 0 := by exact_mod_cast p.2.property.ne'
  have h3 : (e.2.val : ℝ) ≠ 0 := by exact_mod_cast e.2.property.ne'
  field_simp

end Seeker.Bill370
