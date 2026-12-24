/-
name: APFSeeker_one_duplicate_identity_family_at_both_ends_is_exactly_the_extension_test_under_continuity
title: One duplicate identity family at both ends is exactly the extension test under continuity
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The two copies of the idle word always work on the finite families. For a separately continuous fit, transport through this one family at arbitrary ends is equivalent to the full ordered rule.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_continuity_and_repetition_fix_the_ordered_score_on_every_direction_without_endpoint_additivity

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Two occurrences in a family, never a claim of a double operation in one room. -/
theorem duplicate (n : ℕ) : runNum (n := n) [[],[]] =
    (2:ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp [runNum, ract, two_smul]

theorem transport_twice
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (w : List (RMove n)) (x y : Fin n → ℂ) :
    let T := runNum (n := n) [[],[]]
    A x y (T * ract w * T) = A (T *ᵥ x) (Tᴴ *ᵥ y) (ract w) ↔
    A ((2:ℝ) • x) ((2:ℝ) • y) (ract w) = 4 * A x y (ract w) := by
  simp only [duplicate, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul, smul_mulVec, one_mulVec, conjTranspose_smul, star_trivial, conjTranspose_one]
  constructor <;> intro h <;> linarith

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC hd

/-- Repeating each list pays each entry four times in the centered sum. -/
theorem observed (j : Rd n) (P E : List (Outs n)) (w : List (RMove n)) :
    readings m δ C (P ++ P) (E ++ E) w = 4 * readings m δ C P E w := by
  rw [table m δ C hC hd j, table m δ C hC hd j]
  have d (L : List (Outs n)) : famNum (L ++ L) = (2:ℝ) • famNum L := by
    simp [famNum,two_smul]
  rw [d,d,twice_left,twice_right]
  ring

theorem exact_step (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (hl : ∀ (w : List (RMove n)) y, Continuous fun x => A x y (ract w))
    (hr : ∀ (w : List (RMove n)) x, Continuous fun y => A x y (ract w))
    (fit : ∀ w P E, (δ : ℝ) * A (famNum P) (famNum E) (ract w) =
      readings m δ C P E w) :
    (let T := runNum (n := n) [[],[]]
     ∀ w x y, A x y (T * ract w * T) = A (T *ᵥ x) (Tᴴ *ᵥ y) (ract w)) ↔
    ∀ x y, A x y = twoEnded x y := by
  constructor
  · intro h
    apply fixed m δ C hC hd j A hl hr _ fit
    exact fun w x y => (transport_twice A w x y).mp (h w x y)
  · intro h
    dsimp only
    intro w x y
    rw [h, h, twoEnded_context]

end Seeker.Bill369
