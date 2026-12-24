/-
name: APFSeeker_a_closed_test_stable_under_halving_is_fixed_by_its_answers_on_finite_lists
title: A closed test stable under halving is fixed by its answers on finite lists
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Any closed predicate on the reconstructed vector space stable under halving and true of all finite family sums holds everywhere.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_every_direction_on_the_listed_rings_is_approached_by_rescaling_finite_families_of_billed_preparations
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

open Filter Topology

/-- Halving is a rule on a proposed mathematical predicate. This is no extra move. -/
theorem closed_half (j : Rd n) (s : Set (Fin n → ℂ)) (hs : IsClosed s)
    (half : ∀ x : Fin n → ℂ, (2 : ℝ) • x ∈ s → x ∈ s)
    (fin : ∀ P, famNum P ∈ s) (x : Fin n → ℂ) : x ∈ s := by
  refine hs.closure_subset (closure_mono ?_ (directions j x))
  rintro y ⟨k,hk,P,hP⟩
  have hk' : (k : ℝ) ≠ 0 := by positivity
  let a := (k : ℝ)⁻¹
  have halvings (d b : ℕ) : ((b : ℝ) / 2^d) • famNum P ∈ s := by
    induction d with
    | zero =>
      obtain ⟨T,hT⟩ := repeated b P
      simpa [hT] using fin T
    | succ d ih =>
      apply half
      rw [smul_smul, pow_succ, show (2:ℝ) * (b / (2^d * 2)) = b / 2^d by field_simp]
      exact ih
  have hl : Tendsto (fun d : ℕ => (⌊a * 2^d⌋₊ : ℝ) / 2^d) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop (show 0 ≤ a by unfold a; positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  have mem : a • famNum P ∈ s := hs.mem_of_tendsto
    (hl.smul (tendsto_const_nhds (x := famNum P))) (Eventually.of_forall fun d => halvings d _)
  rwa [hP, smul_smul, show a * k = 1 from inv_mul_cancel₀ hk', one_smul] at mem

end Seeker.Bill369
