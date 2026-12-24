/-
name: APFSeeker_the_completed_prices_force_the_ordered_reading_on_every_matrix_without_an_endpoint_law
title: The completed prices force the ordered reading on every matrix without an endpoint law
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Only now compare the unique limit with the chain. Matrix linearity suffices for the extension from runs.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_duplication_at_both_arbitrary_ends_follows_from_the_closure_of_attained_comparisons
import Theorems.Thm_APFSeeker_one_duplicate_identity_family_at_both_ends_is_exactly_the_extension_test_under_continuity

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
include hC hd

theorem chain (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    approaches m δ C j w x y r ↔ r = twoEnded x y (ract w) := by
  let H : Set (Triple n) := {z | z.2 = twoEnded z.1.1 z.1.2 (ract w)}
  have closed : IsClosed H := by
    apply isClosed_eq continuous_snd
    exact Complex.continuous_re.comp
      (continuous_fst.snd.star.dotProduct (continuous_const.matrix_mulVec continuous_fst.fst))
  have sub : samples m δ C j w ⊆ H := by
    rintro _ ⟨p,e,rfl⟩
    change compareAt m δ C j w p e = twoEnded (point m δ C j p) (point m δ C j e) _
    rw [compareAt, table m δ C hC hd j, meter m δ C hC, at_price m δ C hC hd, at_price m δ C hC hd]
    have h1 : (δ : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (p.2.val : ℝ) ≠ 0 := by exact_mod_cast p.2.property.ne'
    have h3 : (e.2.val : ℝ) ≠ 0 := by exact_mod_cast e.2.property.ne'
    simp [twoEnded,mulVec_smul,dotProduct_smul,smul_dotProduct]
    field_simp
  have f : ∀ b, approaches m δ C j w x y b → b = twoEnded x y (ract w) :=
    fun _ h => closed.closure_subset (closure_mono sub h)
  obtain ⟨b,hb,_⟩ := unique m δ C hC hd j w x y
  exact ⟨f r, fun h => (h.trans (f b hb).symm).symm ▸ hb⟩

theorem assignment (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) :
    (∀ w x y, approaches m δ C j w x y (A x y (ract w))) ↔
    ∀ x y, A x y = twoEnded x y := by
  constructor
  · intro fit x y
    apply LinearMap.ext_on (run_span n)
    rintro _ ⟨w,rfl⟩
    exact (chain m δ C hC hd j w x y _).mp (fit w x y)
  · intro h w x y
    rw [h x y]
    exact (chain m δ C hC hd j w x y _).mpr rfl

theorem through_both (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (fit : ∀ w x y, approaches m δ C j w x y (A x y (ract w))) :
    let T := runNum (n := n) [[],[]]
    ∀ w x y, A x y (T * ract w * T) = A (T *ᵥ x) (Tᴴ *ᵥ y) (ract w) := by
  intro T w x y
  exact (transport_twice A w x y).mpr
    (forced m δ C hC hd j w (fun a b => A a b (ract w)) (fit w) x y)

end Seeker.Bill370
