/-
name: APFAuditor_every_member_of_the_one_deciding_family_is_prepared_from_the_seat_run_by_both_members_in_either_order_and_closed_as_one_whole_paid_run
title: Every member of the one deciding family is prepared from the seat, run by both members in either order, and closed, as one whole paid run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 291, Closet 20514f860, auditor/291/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 whole_corner: for every made occupant with capacity for each context's whole drawing and n at least 2, there is one family of preparations of the n times n
 context such that
 1. any map of the member keeps that one family's state positive beside the reference just when it is positive beside every reference; and
 2. for each preparation in it, any run of either member and any closing test: from the seat, prepare, run the two in either order, test, and draw. Both orders
    run and are allowed, draw one and the same set, and are billed one eps a record.
note: The book is empty until the drawing. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
import Definitions.Def_APFSib_OneEventAfterAnother
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily

set_option autoImplicit false

namespace APFAuditor.Corner291

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

open APFSib.K5OnTheOccupant (Maps withReference CompletelyPositive one_joint_preparation_decides)

variable {n : ℕ}

theorem whole_corner (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (hn : 2 ≤ n) :
    ∃ D : Prep (n * n),
      (∀ Φ : Maps n, (withReference n Φ (density D)).PosSemidef ↔ CompletelyPositive Φ) ∧
      ∀ p ∈ D.1, ∀ (v w : List (RMove n)) (t : List (Hold (n * n))),
        let a := holdsOf (firstRun n v)
        let b := holdsOf (secondRun n w)
        let d := marked (doneTo t (doneTo a (doneTo b p)))
        ∀ l ∈ [fromSeat p :: (b ++ a ++ t), fromSeat p :: (a ++ b ++ t)],
          (∃ z y : StM M (n * n), z.2 = ∅ ∧
            Executes (stepM M) (after l (Word.nil (n * n))) (seatM M (n * n)) z ∧
            Executes (stepM M) (testWord l d) (seatM M (n * n)) y ∧ y.2 = d) ∧
          CtM M e C (n * n) (seatM M (n * n)) ⟨_,testWord l d⟩ ∧
          calibration e (n * n) (resource (n * n) ⟨_,testWord l d⟩) = e * d.card := by
  obtain ⟨D, hD⟩ := one_joint_preparation_decides (n := n) (by omega)
  refine ⟨D, hD, ?_⟩
  intro p _ v w t a b d l hl
  have sep : doneTo a (doneTo b p) = doneTo b (doneTo a p) :=
    (the_members_runs_on_a_pair v w).2 p
  have hits : marked (doneTo l (fun _ => true)) = d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · change marked (doneTo (b ++ a ++ t) ((fromSeat p).act (fun _ => true))) = d
      rw [every_reading_is_reached_from_the_seat, doneTo_append, doneTo_append]
    · change marked (doneTo (a ++ b ++ t) ((fromSeat p).act (fun _ => true))) = d
      rw [every_reading_is_reached_from_the_seat, doneTo_append, doneTo_append, ← sep]
  have hx := the_completed_run M e C hC l (seatM M (n * n)) rfl
  dsimp only at hx
  rw [show readAgainst (M.outs (n*n) (seatM M (n*n)).1) = fun _ => true from funext (seatM_reads M _), hits] at hx
  obtain ⟨⟨z,y,hz,go,yes,hd,_⟩,rest⟩ := hx
  exact ⟨⟨z,y,hz,go,yes,hd⟩,rest⟩

end APFAuditor.Corner291
