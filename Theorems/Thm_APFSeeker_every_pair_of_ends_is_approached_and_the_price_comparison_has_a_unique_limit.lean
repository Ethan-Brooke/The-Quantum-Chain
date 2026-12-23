/-
name: APFSeeker_every_pair_of_ends_is_approached_and_the_price_comparison_has_a_unique_limit
title: Every pair of ends is approached and the price comparison has a unique limit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The closure of the triples of two ends and an attained comparison gives exactly one real number for every pair.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_two_signed_output_totals_suffice_to_compute_the_whole_comparison_after_any_run
import Theorems.Thm_APFSeeker_every_direction_on_the_listed_rings_is_approached_by_rescaling_finite_families_of_billed_preparations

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

theorem signs_cont (i : Rd n) :
    Continuous fun x : Fin n → ℂ => signs x i := by
  unfold signs
  have ha : Continuous (fun x : Fin n → ℂ => x i.1) := continuous_apply _
  have hr := Complex.continuous_re.comp ha
  have hi := Complex.continuous_im.comp ha
  split
  · exact hr.neg.sub hi
  · exact hr.neg.add hi

theorem tally_cont (w : List (RMove n)) :
    Continuous fun z : (Fin n → ℂ) × (Fin n → ℂ) => tally w z.1 z.2 := by
  unfold tally
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact ((signs_cont i).comp (continuous_const.matrix_mulVec continuous_fst)).mul
    ((signs_cont i).comp continuous_snd)

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC hd

theorem point_dense (j : Rd n) :
    Dense (Set.range (point m δ C j)) := by
  intro x
  refine closure_mono ?_ (directions j x)
  rintro v ⟨k,hk,P,hP⟩
  refine ⟨⟨P,k,hk⟩,?_⟩
  rw [at_price m δ C hC hd]
  change ((k : ℝ)⁻¹) • famNum P = v
  rw [hP, smul_smul, inv_mul_cancel₀ (show (k : ℝ) ≠ 0 by positivity), one_smul]

theorem graph (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    approaches m δ C j w x y r ↔ r = tally w x y := by
  let A := samples m δ C j w
  let S := Set.range (point m δ C j)
  let f : ((Fin n → ℂ) × (Fin n → ℂ)) → Triple n := fun z => (z, tally w z.1 z.2)
  constructor
  · let H : Set (Triple n) := {z | z.2 = tally w z.1.1 z.1.2}
    have closed : IsClosed H := isClosed_eq continuous_snd ((tally_cont w).comp continuous_fst)
    have sub : A ⊆ H := by
      rintro _ ⟨p,e,rfl⟩
      exact normalized m δ C hC hd j w p e
    exact fun h => closed.closure_subset (closure_mono sub h)
  · rintro rfl
    have cf : Continuous f := continuous_id.prodMk (tally_cont w)
    have sub : Set.MapsTo f (S ×ˢ S) A := by
      rintro ⟨_,_⟩ ⟨⟨p,rfl⟩,⟨e,rfl⟩⟩
      exact ⟨p,e,by simp [f,normalized m δ C hC hd j w p e]⟩
    have d : Dense S := point_dense m δ C hC hd j
    have h : (x,y) ∈ closure (S ×ˢ S) := by
      rw [closure_prod_eq]
      exact ⟨d x,d y⟩
    exact sub.closure cf h

theorem unique (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) :
    ∃! r, approaches m δ C j w x y r := by
  simp only [graph m δ C hC hd]
  exact ⟨_,rfl,fun _ h => h⟩

end Seeker.Bill370
