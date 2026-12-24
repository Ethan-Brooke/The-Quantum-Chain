/-
name: APFSeeker_from_the_same_seat_the_prices_recover_the_numbers_and_fix_the_reading_on_all_three_arguments
title: From the same seat the prices recover the numbers, and fix the reading on all three arguments
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: With the actual preparation included, maximum admitted bills from one seat determine the numbers and the real trilinear reading on the full domain.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_comparisons_on_actual_runs_determine_the_extension_on_every_matrix_and_exchange_ends_on_the_walk_back
import Definitions.Def_APFSeeker_S367_AllThePricesAdmittedFromOneSeat

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)
include hC

/-- From the common seat, allow exactly the subdraws and realize the maximum in one
complete execution. Each alternative includes the preparation, run and comparison. -/
theorem from_seat (p : Outs n) (w : List (RMove n)) (e : Outs n) :
    let S := lastSet w e p
    (∀ R, CtM m δ C n (seatM m n) ⟨n, offered p w e R⟩ ↔ R ⊆ S) ∧
    (∃ y, Executes (stepM m) (offered p w e S) (seatM m n) y ∧ y.2 = S) ∧
    IsGreatest (offers m δ C p w e) (cash δ w e p) ∧
    cash δ w e p ≤ (C n : ℝ) := by
  intro S
  let l := [fromSeat p] ++ path w e
  have eq : marked (doneTo l (readAgainst (m.outs n (seatM m n).1))) = S := by
    have seat : readAgainst (m.outs n (seatM m n).1) = fun _ => true :=
      funext fun o => seatM_reads m n o
    unfold l
    rw [seat, doneTo_append]
    change marked (doneTo (path w e) ((fromSeat p).act (fun _ => true))) = S
    rw [every_reading_is_reached_from_the_seat]
    rfl
  have ha : ∀ R, CtM m δ C n (seatM m n) ⟨n, offered p w e R⟩ ↔ R ⊆ S := by
    intro R
    rw [← eq]
    exact APFAuditor.Fixed279.exactMenu m δ C hC l (seatM m n) rfl R
  have hr := the_completed_run m δ C hC l (seatM m n) rfl
  dsimp only at hr
  rw [eq] at hr
  obtain ⟨⟨_,y,_,_,run,kept,_⟩,adm,_⟩ := hr
  have hcash : cash δ w e p =
      (calibration δ n (resource n ⟨n, offered p w e S⟩) : ℝ) := by
    unfold cash offered
    rw [bill, bill, testWord_draws, testWord_draws]
  refine ⟨ha, ⟨y, run, kept⟩, ⟨⟨S, adm, hcash⟩, ?_⟩, ?_⟩
  · rintro b ⟨R, ok, rfl⟩
    rw [hcash]
    apply NNReal.coe_le_coe.mpr
    unfold offered
    rw [bill, bill, testWord_draws, testWord_draws]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card ((ha R).mp ok)) bot_le
  · rw [hcash]
    exact NNReal.coe_le_coe.mpr adm.2

theorem paid_eq (p : Outs n) (w : List (RMove n)) (e : Outs n) :
    paidMax m δ C p w e = cash δ w e p :=
  (from_seat m δ C hC p w e).2.2.1.csSup_eq

theorem bill_recovery (j : Rd n) (P : List (Outs n)) :
    fromBills m δ C j P = recovered δ j P := by
  simp only [fromBills, recovered, paid_eq m δ C hC]
  rfl

variable (hd : 0 < δ)
include hd

/-- An identification that starts and ends with functions, with no representation
required on the left beyond the prices of the admissible original words. -/
theorem price_to_number (j : Rd n) (P : List (Outs n)) :
    fromBills m δ C j P = famNum P := by
  rw [bill_recovery m δ C hC, identify δ hd]

theorem every_run (j : Rd n) (p e : Outs n) (w : List (RMove n)) :
    paidMax m δ C p w e - (δ : ℝ) * n =
      (δ : ℝ) * twoEnded (fromBills m δ C j [p]) (fromBills m δ C j [e]) (ract w) := by
  rw [paid_eq m δ C hC, bill_recovery m δ C hC, bill_recovery m δ C hC, ordered δ hd j]

/-- Word prices alone determine every real trilinear extension, including the choice of order. -/
theorem pin (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (ha : ∀ M, ∃ B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ, ∀ x y, B x y = A x y M)
    (h : ∀ (w : List (RMove n)) k l,
      (δ : ℝ) * A (fromBills m δ C j [panel j k]) (fromBills m δ C j [panel j l]) (ract w) =
        paidMax m δ C (panel j k) w (panel j l) - (δ : ℝ) * n) :
    ∀ x y, A x y = twoEnded x y := by
  apply unique_all δ hd j A ha
  intro w k l
  simpa only [bill_recovery m δ C hC, singleton δ hd, paid_eq m δ C hC] using h w k l

theorem out_and_back (j : Rd n) (p e : Outs n) (w : List (RMove n)) :
    paidMax m δ C e (rwalkBack w) p = paidMax m δ C p w e := by
  rw [paid_eq m δ C hC, paid_eq m δ C hC, reversal δ hd j]

omit hC hd in
/-- An actual excursion and walk back before a draw. We assert equality of all paid
futures, allowing the raw implementation to contain unobserved detail. -/
theorem before_draw (x : Bare m n) (w : List (RMove n)) :
    let l := holdsOf w ++ holdsOf (rwalkBack w)
    let W := after l (Word.nil n)
    (∃ y : StM m n, Executes (stepM m) W x.1 y ∧ y.2 = ∅ ∧
      CtM m δ C n y = CtM m δ C n x.1) ∧
    CtM m δ C n x.1 ⟨n, W⟩ ∧ calibration δ n (resource n ⟨n,W⟩) = 0 := by
  intro l W
  obtain ⟨y, empty, hout, runs⟩ := holds_run m l x.1 x.2
  have go : Executes (stepM m) W x.1 y := runs _ y rfl
  have zero : calibration δ n (resource n ⟨n,W⟩) = 0 := by
    unfold W
    rw [bill, after_draws]
    change δ * ((∅ : Finset (Rd n)).card : NNReal) = 0
    simp
  refine ⟨⟨y,go,empty,?_⟩,⟨⟨y,go⟩,zero.le.trans bot_le⟩,zero⟩
  have back : ∀ p, doneTo l p = p := by
    intro p
    apply phases_tell_all
    unfold l
    rw [doneTo_append, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does,
      ← the_adjoint_of_a_runs_matrix_is_its_walk_back, mulVec_mulVec, ract_unitary, one_mulVec]
  rw [back] at hout
  have ho := what_reads_alike_is_one_object m δ C y x.1 empty x.2 hout
  exact congrArg (Quot.lift (fun z => CtM m δ C n z) fun _ _ h => h) ho

/-- Equality of reconstructed numbers is exactly agreement under all centred
comparisons after arbitrary inserted runs. Every test uses a fresh seat. -/
theorem all_choices (j : Rd n) (P Q : List (Outs n)) :
    fromBills m δ C j P = fromBills m δ C j Q ↔
    ∀ (w : List (RMove n)) e,
    (P.map fun p => paidMax m δ C p w e - (δ : ℝ) * n).sum =
    (Q.map fun q => paidMax m δ C q w e - (δ : ℝ) * n).sum := by
  simp only [bill_recovery m δ C hC, paid_eq m δ C hC]
  constructor
  · intro h w e
    change tab δ w P e = tab δ w Q e
    rw [row δ hd j, row δ hd j, h]
  · intro h
    have eq : prices δ j P = prices δ j Q := funext fun i => h [] (panel j i)
    rw [recovered, recovered, eq]

/-- Cancellation of the reading does not cancel the separate bills for the two trials. -/
theorem cancellation (j : Rd n) (p : Outs n) :
    let q : Outs n := fun i => !(p i)
    fromBills m δ C j [p,q] = fromBills m δ C j [] ∧
    ∀ (w : List (RMove n)) e, paidMax m δ C p w e + paidMax m δ C q w e =
      2 * (δ : ℝ) * n := by
  intro q
  have h : prices δ j [p,q] = prices δ j [] := by
    rw [families δ hd]
    funext i
    cases he : p i <;> simp [oriented, q, he]
  have b : fromBills m δ C j [p,q] = fromBills m δ C j [] := by
    rw [bill_recovery m δ C hC, bill_recovery m δ C hC, recovered, recovered, h]
  refine ⟨b, ?_⟩
  intro w e
  have hc := (all_choices m δ C hC hd j [p,q] []).mp b w e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
  linarith

end Seeker.Bill367
