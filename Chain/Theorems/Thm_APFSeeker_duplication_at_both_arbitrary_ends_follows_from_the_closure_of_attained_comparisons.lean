/-
name: APFSeeker_duplication_at_both_arbitrary_ends_follows_from_the_closure_of_attained_comparisons
title: Duplication at both arbitrary ends follows from the closure of attained comparisons
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Any assignable reading approximated to every positive tolerance by actual trials has the duplication rule on arbitrary ends. No regularity is postulated of it.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_raw_charges_double_on_each_end_and_the_paired_reference_keeps_its_price
import Theorems.Thm_APFSeeker_every_pair_of_ends_is_approached_and_the_price_comparison_has_a_unique_limit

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

/-- An operational restatement of membership in the closed graph. A tolerance
always asks for one finite table, including the separate reference experiments. -/
theorem tolerance (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    approaches m δ C j w x y r ↔
      ∀ ε : ℝ, 0 < ε → ∃ p e : Batch n, dist x (point m δ C j p) < ε ∧
        dist y (point m δ C j e) < ε ∧ |r - compareAt m δ C j w p e| < ε := by
  rw [approaches, Metric.mem_closure_iff]
  constructor
  · intro h ε pos
    obtain ⟨z,⟨p,e,rfl⟩,hz⟩ := h ε pos
    exact ⟨p,e,by simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff, and_assoc] using hz⟩
  · intro h ε pos
    obtain ⟨p,e,hp,he,hr⟩ := h ε pos
    refine ⟨_,⟨p,e,rfl⟩,?_⟩
    simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff,and_assoc] using And.intro hp (And.intro he hr)

include hC hd

/-- The value exists uniquely before and after the end change, and the latter
is forced by the former. There is no hypothesis about how a reading scales. -/
theorem duplication (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) :
    ∃! r, approaches m δ C j w x y r ∧
      ∀ s, approaches m δ C j w ((2:ℝ) • x) ((2:ℝ) • y) s ↔ s = 4*r := by
  obtain ⟨r,hr,only⟩ := unique m δ C hC hd j w x y
  refine ⟨r, ⟨hr, fun s => ?_⟩, fun b hb => only b hb.1⟩
  have a := twice m δ C hC hd j w x y r hr
  exact ⟨fun k => (unique m δ C hC hd j w _ _).unique k a, fun h => h.symm ▸ a⟩

theorem forced (j : Rd n) (w : List (RMove n))
    (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ)
    (fit : ∀ x y, approaches m δ C j w x y (F x y)) (x y : Fin n → ℂ) :
    F ((2:ℝ) • x) ((2:ℝ) • y) = 4 * F x y :=
  (unique m δ C hC hd j w _ _).unique (fit _ _)
    (twice m δ C hC hd j w x y _ (fit x y))

end Seeker.Bill370
