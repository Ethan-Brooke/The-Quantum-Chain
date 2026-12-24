/-
name: APFSeeker_the_numbers_recovered_from_bills_turn_with_the_rings_and_give_the_two_ended_reading_for_every_run
title: The numbers recovered from bills turn with the rings, and give the two-ended reading for every run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The reconstructed numbers follow every inserted ring word. The separately charged comparisons recover exactly the ordered family score.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_fixed_billed_tests_recover_every_signed_count_and_distinguish_exactly_the_objects_at_the_clear_cut

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

variable (δ : NNReal)

/-- The signed counts, put into coordinates, give precisely the sum of the phases. -/
theorem coordinates (P : List (Outs n)) :
    asNumber (fun i => (oriented P i : ℝ)) = famNum P := by
  induction P with
  | nil => funext i; simp [asNumber, oriented, famNum, Complex.ext_iff]
  | cons p P ih =>
    rw [famNum_cons, ← ih]
    funext i
    have os : ∀ j, oriented (p :: P) j = (if p j then 1 else -1) + oriented P j :=
      fun _ => rfl
    cases hx : p (i,false) <;> cases hy : p (i,true) <;>
      simp [Complex.ext_iff, asNumber, os, phases, hx, hy, ph] <;>
      (try constructor) <;> ring

variable (hd : 0 < δ)
include hd

theorem identify (j : Rd n) (P : List (Outs n)) :
    recovered δ j P = famNum P := by
  unfold recovered
  rw [invert δ hd, coordinates]

theorem singleton (j : Rd n) (p : Outs n) : recovered δ j [p] = phases p := by
  rw [identify δ hd]
  simp [famNum]

/-- Applying the physical run first and then reconstructing gives the action of its matrix. -/
theorem transport (j : Rd n) (w : List (RMove n)) (P : List (Outs n)) :
    recovered δ j (P.map (doneTo (holdsOf w))) = ract w *ᵥ recovered δ j P := by
  rw [identify δ hd, identify δ hd, runs_of_a_family]

/-- The first comparison with the charged two-ended expression is made here. -/
theorem ordered (j : Rd n) (w : List (RMove n)) (e p : Outs n) :
    cash δ w e p - (δ : ℝ) * n =
      (δ : ℝ) * twoEnded (recovered δ j [p]) (recovered δ j [e]) (ract w) := by
  rw [singleton δ hd, singleton δ hd, calibration_eq]
  have h := the_score_counts_what_is_read_alike e (doneTo (holdsOf w) p)
  rw [a_run_does_what_its_matrix_does] at h
  have ht : score (phases e) (ract w *ᵥ phases p) = twoEnded (phases p) (phases e) (ract w) := by
    rw [score_eq]
    simp [twoEnded, dotProduct, Complex.re_sum]
  rw [← ht, h]
  ring

theorem row (j : Rd n) (w : List (RMove n)) (e : Outs n) (P : List (Outs n)) :
    tab δ w P e = (δ : ℝ) * twoEnded (recovered δ j P) (phases e) (ract w) := by
  rw [identify δ hd]
  induction P with
  | nil => simp [tab, famNum, twoEnded_zero_in]
  | cons p P ih =>
    change cash δ w e p - (δ : ℝ) * n + tab δ w P e = _
    rw [ordered δ hd j, singleton δ hd, singleton δ hd, ih, famNum_cons, twoEnded_add_in, mul_add]

/-- The complete ordered table, including repeats, is fixed on all three finite lists. -/
theorem full (j : Rd n) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) :
    (E.map fun e => (S.map fun w => tab δ w P e).sum).sum =
      (δ : ℝ) * twoEnded (recovered δ j P) (recovered δ j E) (runNum S) := by
  have h : ∀ e, (S.map fun w => tab δ w P e).sum =
      (δ : ℝ) * twoEnded (recovered δ j P) (phases e) (runNum S) := by
    intro e
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
      rw [List.map_cons, List.sum_cons, row δ hd j, ih,
        show runNum (w :: S) = ract w + runNum S from rfl, map_add, mul_add]
  rw [identify δ hd j E]
  induction E with
  | nil => simp [famNum, twoEnded_zero_out]
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, h, ih, famNum_cons, twoEnded_add_out, mul_add]

end Seeker.Bill367
