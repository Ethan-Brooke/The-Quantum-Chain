/-
name: APFSeeker_finite_accounts_reach_every_pair_and_duplicating_the_accounts_quadruples_the_billed_result
title: Finite accounts reach every pair and duplicating the accounts quadruples the billed result
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Every pair, even at arbitrary real coordinates, can be evaluated by finite arithmetic on one setting. The two duplicate lists give four copies of the complete center account.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S370_BothEndsFromOneSeatByFiniteRunAccounts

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

theorem hits (j : Rd n) (x : Fin n → ℂ) : col j x *ᵥ basePoint n = x := by
  funext i
  simp [col, mulVec, dotProduct, basePoint, famNum, high, phases, ph]

theorem presentation (j : Rd n) (x : Fin n → ℂ) :
    ∃ P : Ledger n, accountMap P *ᵥ basePoint n = x := by
  obtain ⟨P,hP⟩ := represents (col j x)
  exact ⟨P, by rw [hP,hits]⟩

theorem append_map (P : Ledger n) :
    accountMap (P ++ P) = (2:ℝ) • accountMap P := by
  simp [accountMap, two_smul]

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

theorem append_read (L : Ledger n) :
    account m δ C (L ++ L) [high n] [high n] =
      2 * account m δ C L [high n] [high n] := by
  simp [account, two_mul]

/-- The new witnesses are exactly two copies of each end and four copies
of L. There are no new coefficients in the witnesses. -/
theorem by_copies (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) (s : ℝ)
    (h : fromOne m δ C X x y s) :
    fromOne m δ C X ((2:ℝ) • x) ((2:ℝ) • y) (4*s) := by
  obtain ⟨P,E,L,hp,he,hl,hs⟩ := h
  refine ⟨P ++ P, E ++ E, (L ++ L) ++ (L ++ L), ?_, ?_, ?_, ?_⟩
  · rw [append_map, smul_mulVec, hp]
  · rw [append_map, smul_mulVec, he]
  · rw [append_map, append_map, append_map, append_map,
      conjTranspose_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hl]
  · rw [append_read, append_read, hs]
    ring

include hd in
theorem exists_one (j : Rd n) (X : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    ∃ s, fromOne m δ C X x y s := by
  obtain ⟨P,hp⟩ := presentation j x
  obtain ⟨E,he⟩ := presentation j y
  obtain ⟨L,hl⟩ := represents ((accountMap E)ᴴ * X * accountMap P)
  have d : (δ:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  exact ⟨account m δ C L [high n] [high n] / (δ:ℝ), P, E, L, hp, he, hl, by field_simp⟩

end Seeker.Bill370
