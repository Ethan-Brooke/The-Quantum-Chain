/-
name: APFSeeker_on_the_rebuilt_occupant_a_completed_comparison_uses_the_greatest_admitted_draw_and_its_whole_bill
title: On the rebuilt occupant a completed comparison uses the greatest admitted draw, and its whole bill
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: An inserted run and its comparison have a unique greatest admitted draw, executed at its full charge. Recover the centered count directly from that charge.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S367_ComparisonsOnEmptyRecordsAndTheFixedListOfTests

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

include hC in
/-- Fix the test before the input. Every subdraw of one maximal offer is admitted.
The largest draw runs to the stated kept set and pays the entire stated calibration. -/
theorem menu (x : Bare m n) (w : List (RMove n)) (e : Outs n) :
    let S := lastSet w e (reads m x)
    let test := testWord (path w e)
    (∀ R, CtM m δ C n x.1 ⟨n, test R⟩ ↔ R ⊆ S) ∧
    (∃ y, Executes (stepM m) (test S) x.1 y ∧ y.2 = S) ∧
    CtM m δ C n x.1 ⟨n, test S⟩ ∧
    calibration δ n (resource n ⟨n, test S⟩) = δ * S.card ∧
    cash δ w e (reads m x) ≤ (C n : ℝ) := by
  intro S test
  obtain ⟨⟨_, y, _, _, execute, keep, _⟩, adm, cost⟩ :=
    the_completed_run m δ C hC (path w e) x.1 x.2
  refine ⟨APFAuditor.Fixed279.exactMenu m δ C hC (path w e) x.1 x.2,
    ⟨y, execute, keep⟩, adm, cost, ?_⟩
  unfold cash
  exact_mod_cast (show calibration δ n (resource n ⟨n, test S⟩) ≤ C n from adm.2)

/-- Each preparation used by the table has a representative produced from the seat by free holds. -/
theorem prepare (p : Outs n) :
    ∃ (x : Bare m n) (l : List (Hold n)), reads m x = p ∧
      Executes (stepM m) (after l (Word.nil n)) (seatM m n) x.1 ∧
      drawn (after l (Word.nil n)) = ∅ ∧
      calibration δ n (resource n ⟨n, after l (Word.nil n)⟩) = 0 := by
  obtain ⟨z, h0, h1, h2⟩ := holds_run m [fromSeat p] (seatM m n) rfl
  have h3 : drawn (after [fromSeat p] (Word.nil n)) = ∅ := after_draws _ _
  refine ⟨⟨z, h0⟩,[fromSeat p],?_,h2 _ z rfl,h3,?_⟩
  · change readAgainst (m.outs n z.1) = p
    rw [h1, show readAgainst (m.outs n (seatM m n).1) = fun _ => true from funext fun o => seatM_reads m n o]
    exact every_reading_is_reached_from_the_seat p
  · rw [bill,h3]
    simp

/-- The price formula involves only agreement of listed outputs. -/
theorem calibration_eq (w : List (RMove n)) (e p : Outs n) :
    cash δ w e p = (δ : ℝ) * alike e (doneTo (holdsOf w) p) := by
  unfold cash
  rw [bill, testWord_draws]
  unfold lastSet path
  rw [doneTo_append, what_reads_marked_at_the_end _ e _ (every_reading_has_a_test e)]
  simp

/-- Each launch contributes the difference from half the price of the full list. -/
theorem centered (e p : Outs n) :
    cash δ [] e p - (δ : ℝ) * n =
      (δ : ℝ) / 2 * ∑ i : Rd n, (if e i = p i then (1 : ℝ) else -1) := by
  rw [calibration_eq]
  change (δ : ℝ) * (alike e p : ℝ) - _ = _
  have eq : ∀ i : Rd n, (if e i = p i then (1 : ℝ) else -1) =
      2 * (if e i = p i then (1 : ℝ) else 0) - 1 := by
    intro i
    split <;> norm_num
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, mul_one, alike, Finset.card_filter]
  push_cast
  ring

end Seeker.Bill367
