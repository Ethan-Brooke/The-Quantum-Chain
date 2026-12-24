/-
name: APFSeeker_every_matrix_has_an_account_of_whole_comparison_prices_and_every_entry_has_a_paying_word
title: Every matrix has an account of whole comparison prices, and every entry has a paying word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Each summand comes from an attained maximum. Real coefficients are external arithmetic. Every matrix has a finite such account.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S369_RealAccountsOfBilledRuns

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

theorem represents (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ L, accountMap L = A := by
  have h : A ∈ Submodule.span ℝ (Set.range (ract (n := n))) := by
    rw [run_span]
    trivial
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    exact ⟨[(1,w)], by simp [accountMap]⟩
  | zero => exact ⟨[], by simp [accountMap]⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,rfl⟩ := hx
    obtain ⟨K,rfl⟩ := hy
    exact ⟨L ++ K, by simp [accountMap]⟩
  | smul c x _ hx =>
    obtain ⟨L,rfl⟩ := hx
    refine ⟨L.map (fun a => (c*a.1,a.2)), ?_⟩
    simp [accountMap, List.map_map, Function.comp_def, smul_smul, List.smul_sum]

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC

theorem pays (p e : Outs n) (w : List (RMove n)) :
    ∃ y, Executes (stepM m) (offered p w e (lastSet w e p)) (seatM m n) y ∧
    y.2 = lastSet w e p ∧
    CtM m δ C n (seatM m n) ⟨n, offered p w e (lastSet w e p)⟩ ∧
    paidMax m δ C p w e =
      (calibration δ n (resource n ⟨n, offered p w e (lastSet w e p)⟩) : ℝ) ∧
    paidMax m δ C p w e ≤ (C n : ℝ) := by
  obtain ⟨ha,⟨y,r,k⟩,_,h⟩ := from_seat m δ C hC p w e
  rw [paid_eq m δ C hC]
  refine ⟨y,r,k,(ha _).mpr (Finset.Subset.refl _),?_,h⟩
  unfold cash offered
  rw [bill, bill, testWord_draws, testWord_draws]

include hd

theorem table (j : Rd n) (P E : List (Outs n)) (w : List (RMove n)) :
    readings m δ C P E w = (δ : ℝ) * twoEnded (famNum P) (famNum E) (ract w) := by
  have h := full δ hd j E [w] P
  simpa only [readings, tab, paid_eq m δ C hC, identify δ hd, runNum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h

theorem valuation (j : Rd n) (L : List (ℝ × List (RMove n))) (P E : List (Outs n)) :
    account m δ C L P E = (δ : ℝ) * twoEnded (famNum P) (famNum E) (accountMap L) := by
  induction L with
  | nil => simp [account, accountMap]
  | cons a L ih =>
    change a.1 * readings m δ C P E a.2 + account m δ C L P E =
      (δ : ℝ) * twoEnded (famNum P) (famNum E) (a.1 • ract a.2 + accountMap L)
    rw [table m δ C hC hd j, ih, map_add, map_smul, smul_eq_mul]
    ring

end Seeker.Bill369
