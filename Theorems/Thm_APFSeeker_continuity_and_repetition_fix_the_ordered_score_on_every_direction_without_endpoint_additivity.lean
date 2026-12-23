/-
name: APFSeeker_continuity_and_repetition_fix_the_ordered_score_on_every_direction_without_endpoint_additivity
title: Continuity and repetition fix the ordered score on every direction, without endpoint additivity
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Separate continuity and simultaneous doubling at the two ends suffice on actual words. A matrix-linear reading is then fixed everywhere.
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

/-- One simultaneous rule. No separate scaling or addition in either end is required. -/
theorem joint_rule (j : Rd n) (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ)
    (hl : ∀ y, Continuous (fun x => F x y)) (hr : ∀ x, Continuous (F x))
    (hdbl : ∀ x y, F ((2:ℝ) • x) ((2:ℝ) • y) = 4 * F x y)
    (hz : ∀ P E, F (famNum P) (famNum E) = 0) :
    ∀ x y, F x y = 0 := by
  have one (y : Fin n → ℂ) : ∀ P, F (famNum P) y = 0 := by
    refine closed_half j {v | ∀ P, F (famNum P) v = 0}
      (by rw [Set.ofPred_forall]; exact isClosed_iInter fun P => isClosed_eq (hr (famNum P)) continuous_const) ?_
      (fun E P => hz P E) y
    intro v hv P
    obtain ⟨Q,hQ⟩ := repeated 2 P
    have k : F (famNum Q) ((2:ℝ) • v) = 0 := hv Q
    rw [hQ, Nat.cast_ofNat, hdbl] at k
    exact (mul_eq_zero.mp k).resolve_left (by norm_num)
  intro x
  refine closed_half j {u | ∀ y, F u y = 0}
    (by rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (hl y) continuous_const) ?_
    (fun P y => one y P) x
  intro u hu y
  have k : F ((2:ℝ) • u) ((2:ℝ) • y) = 0 := hu _
  rw [hdbl] at k
  exact (mul_eq_zero.mp k).resolve_left (by norm_num)

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC hd

theorem no_endpoint_addition (j : Rd n) (w : List (RMove n))
    (B : (Fin n → ℂ) → (Fin n → ℂ) → ℝ)
    (hl : ∀ y, Continuous (fun x => B x y)) (hr : ∀ x, Continuous (B x))
    (hdbl : ∀ x y, B ((2:ℝ) • x) ((2:ℝ) • y) = 4 * B x y)
    (fit : ∀ P E, (δ : ℝ) * B (famNum P) (famNum E) = readings m δ C P E w) :
    ∀ x y, B x y = twoEnded x y (ract w) := by
  have eq := joint_rule j (fun x y => B x y - twoEnded x y (ract w))
    (fun y => (hl y).sub (c_left _ y)) (fun x => (hr x).sub (c_right _ x))
    (by intro x y; rw [hdbl, twice_left, twice_right]; ring)
    (by
      intro P E
      apply sub_eq_zero.mpr
      exact mul_left_cancel₀ (by exact_mod_cast hd.ne' : (δ:ℝ) ≠ 0)
        ((fit P E).trans (table m δ C hC hd j P E w)))
  exact fun x y => sub_eq_zero.mp (eq x y)

theorem fixed (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (hl : ∀ (w : List (RMove n)) y, Continuous fun x => A x y (ract w))
    (hr : ∀ (w : List (RMove n)) x, Continuous fun y => A x y (ract w))
    (hdbl : ∀ (w : List (RMove n)) x y,
      A ((2:ℝ) • x) ((2:ℝ) • y) (ract w) = 4 * A x y (ract w))
    (fit : ∀ w P E, (δ : ℝ) * A (famNum P) (famNum E) (ract w) =
      readings m δ C P E w) :
    ∀ x y, A x y = twoEnded x y := by
  intro x y
  apply LinearMap.ext_on (run_span n)
  rintro _ ⟨w,rfl⟩
  exact no_endpoint_addition m δ C hC hd j w (fun a b => A a b (ract w))
    (hl w) (hr w) (hdbl w) (fit w) x y

end Seeker.Bill369
