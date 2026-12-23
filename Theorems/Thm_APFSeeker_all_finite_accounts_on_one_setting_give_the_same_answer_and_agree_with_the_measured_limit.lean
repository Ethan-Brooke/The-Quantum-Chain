/-
name: APFSeeker_all_finite_accounts_on_one_setting_give_the_same_answer_and_agree_with_the_measured_limit
title: All finite accounts on one setting give the same answer and agree with the measured limit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The price sum at the one setting is independent of the account chosen. The finite and limiting calculations agree.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_finite_accounts_reach_every_pair_and_duplicating_the_accounts_quadruples_the_billed_result
import Theorems.Thm_APFSeeker_duplication_at_both_arbitrary_ends_follows_from_the_closure_of_attained_comparisons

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

theorem dot (x y : Fin n → ℂ) :
    (∑ i, signs x i * signs y i) / 2 = (star y ⬝ᵥ x).re := by
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [signs, Complex.mul_re]
  ring

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC

theorem one_total (L : Ledger n) :
    account m δ C L [high n] [high n] =
      (δ:ℝ) * (star (basePoint n) ⬝ᵥ (accountMap L *ᵥ basePoint n)).re := by
  induction L with
  | nil => simp [account,accountMap]
  | cons b L ih =>
    change b.1 * readings m δ C [high n] [high n] b.2 +
      account m δ C L [high n] [high n] =
      (δ:ℝ) * (star (basePoint n) ⬝ᵥ ((b.1 • ract b.2 + accountMap L) *ᵥ basePoint n)).re
    rw [by_counts m δ C hC, tally, dot, ih, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    simp only [basePoint, Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring

include hd

theorem one_value (j : Rd n) (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) (s : ℝ) :
    fromOne m δ C X x y s ↔ s = (star y ⬝ᵥ (X *ᵥ x)).re := by
  have f : ∀ t, fromOne m δ C X x y t → t = (star y ⬝ᵥ (X *ᵥ x)).re := by
    rintro t ⟨P,E,L,rfl,rfl,hl,ht⟩
    apply mul_left_cancel₀ (by exact_mod_cast hd.ne' : (δ:ℝ) ≠ 0)
    rw [← ht, one_total m δ C hC, hl, star_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  obtain ⟨t,ht⟩ := exists_one m δ C hd j X x y
  exact ⟨f s,fun h => (h.trans (f t ht).symm).symm ▸ ht⟩

theorem one_unique (j : Rd n) (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    ∃! s, fromOne m δ C X x y s ∧
      ∀ t, fromOne m δ C X ((2:ℝ) • x) ((2:ℝ) • y) t ↔ t = 4*s := by
  obtain ⟨s,hs⟩ := exists_one m δ C hd j X x y
  have h := by_copies m δ C X x y s hs
  rw [one_value m δ C hC hd j] at h
  refine ⟨s, ⟨hs,fun t => ?_⟩, fun b hb => ?_⟩
  · rw [one_value m δ C hC hd j,h]
  · exact ((one_value m δ C hC hd j X x y b).mp hb.1).trans
      ((one_value m δ C hC hd j X x y s).mp hs).symm

theorem agreement (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (s : ℝ) :
    fromOne m δ C (ract w) x y s ↔ approaches m δ C j w x y s := by
  rw [one_value m δ C hC hd j, graph m δ C hC hd, tally, dot]

end Seeker.Bill370
