/-
name: APFSeeker_the_raw_charges_double_on_each_end_and_the_paired_reference_keeps_its_price
title: The raw charges double on each end and the paired reference keeps its price
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: Concatenate lists without changing their price reference. This doubles each coordinate and gives four copies of the comparison charge.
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

theorem twice_table (w : List (RMove n)) (P E : List (Outs n)) :
    readings m δ C (P ++ P) (E ++ E) w = 4 * readings m δ C P E w := by
  have one : ∀ A B : List (Outs n),
      readings m δ C (A ++ A) B w = 2 * readings m δ C A B w := by
    intro A B
    induction B with
    | nil => simp [readings]
    | cons b B ih =>
      simp only [readings, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
      rw [ih]
      ring
  rw [one]
  simp only [readings, List.map_append, List.sum_append]
  ring

theorem twice_compare (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    compareAt m δ C j w (again p) (again e) = 4 * compareAt m δ C j w p e := by
  change readings m δ C (p.1 ++ p.1) (e.1 ++ e.1) w / referenceBill m δ C j p e = _
  rw [twice_table, mul_div_assoc, compareAt]

include hC hd

theorem twice_point (j : Rd n) (p : Batch n) :
    point m δ C j (again p) = (2:ℝ) • point m δ C j p := by
  rw [at_price m δ C hC hd, at_price m δ C hC hd]
  simp [again, famNum, smul_add, two_smul]

theorem twice_samples (j : Rd n) (w : List (RMove n)) {t : Triple n}
    (ht : t ∈ samples m δ C j w) :
    (((2:ℝ) • t.1.1, (2:ℝ) • t.1.2), 4 * t.2) ∈ samples m δ C j w := by
  obtain ⟨p,e,rfl⟩ := ht
  refine ⟨again p, again e, ?_⟩
  simp only [twice_point m δ C hC hd, twice_compare]

/-- The same audited end change on every finite precision triple.
There is no postulate of a continuous reading here. -/
theorem twice (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ)
    (h : approaches m δ C j w x y r) :
    approaches m δ C j w ((2:ℝ) • x) ((2:ℝ) • y) (4*r) := by
  let f : Triple n → Triple n := fun t => (((2:ℝ) • t.1.1, (2:ℝ) • t.1.2), 4*t.2)
  have cf : Continuous f := by unfold f; fun_prop
  have sub : Set.MapsTo f (samples m δ C j w) (samples m δ C j w) :=
    fun _ ht => twice_samples m δ C hC hd j w ht
  exact sub.closure cf h

end Seeker.Bill370
