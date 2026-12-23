/-
name: APFAuditor_every_whole_run_that_serves_the_rebuilt_occupant_from_its_seat_fills_the_book_at_two_g_epsilon_and_ends_in_one_and_the_same_object
title: Every whole run that serves the rebuilt occupant from its seat fills the book, at two g epsilon, and ends in one and the same object
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. preserves: a word that runs keeps every drawn reading true.
 2. everyFinish: a word of the occupant's joint class that runs from the seat of g rings draws every output, is billed two g epsilon, is allowed, and ends in one class of B01.
note: So the end object does not say which answer was written first. It is said of the rebuilt occupant that draws all its tasks, and not of a history kept on a larger one. That a number says how often an answer comes is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_EveryDrawnReadingIsTrue
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries

set_option autoImplicit false

namespace APFAuditor.Finish296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (cap : ∀ g, e * (2 * g : ℕ) ≤ C g)

theorem preserves : ∀ {g h : ℕ} (w : Word Fr g h) (x : StM m g) (y : StM m h),
    Executes (stepM m) w x y → live m x → live m y
  | _, _, .nil _, x, y, run, ok => by
    have eq : x = y := run
    exact eq ▸ ok
  | _, _, .cons (.hold _) w, _, y, run, ok => by
    obtain ⟨z,⟨hz,h⟩,rest⟩ := run
    apply preserves w z y rest
    intro r hr
    rw [hz] at hr
    exact (h r hr).trans (ok r hr)
  | _, _, .cons (.draw o) w, _, y, run, ok => by
    obtain ⟨z,⟨hz,h⟩,rest⟩ := run
    apply preserves w z y rest
    rw [hz]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | old
    · exact h
    · exact ok r old

/-- On the rebuilt all-tasks occupant, every actually executed full server
from its named seat exhausts the listed book. Its final object is fixed. -/
theorem everyFinish {g : ℕ} (w : Word Fr g g) (y : StM m g)
    (serves : pr g w ∈ JM m e C cap g (occupantM m e C cap g).carried)
    (runs : Executes (stepM m) w (seatM m g) y) :
    drawn w = Finset.univ ∧ y.2 = Finset.univ ∧
    calibration e g (resource g ⟨g,w⟩) = e * (2 * g : ℕ) ∧
    CtM m e C g (seatM m g) ⟨g,w⟩ ∧
    APFB01.physicalClass (CtM m e C g) y =
      APFB01.physicalClass (CtM m e C g) ((seatM m g).1,Finset.univ) := by
  have used : drawn w = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    have h := (drawsM_iff m e C cap (pr g w) (tkM m e C cap g r)).1
      (serves _ ((none_is_left_out m e C cap g).1 _))
    rw [nmM_tkM] at h
    exact h
  have full : y.2 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    exact what_is_drawn_stays w _ _ rfl (a_run_is_seen_as_a_run m w _ _ runs) r
      (Or.inl (used.symm ▸ Finset.mem_univ r))
  have cost : calibration e g (resource g ⟨g,w⟩) = e * (2 * g : ℕ) := by
    rw [bill]
    change e * ((drawn w).card : NNReal) = _
    rw [used,Finset.card_univ]
    simp [Rd,mul_comm]
  have ok := preserves m w _ _ runs (fun r h => (Finset.notMem_empty r h).elim)
  refine ⟨used,full,cost,⟨⟨y,runs⟩,cost.le.trans (cap g)⟩,?_⟩
  have eq : readAgainst (m.outs g y.1) = readAgainst (m.outs g (seatM m g).1) :=
    funext fun r => (ok r (by rw [full]; exact Finset.mem_univ _)).trans (seatM_reads m g r).symm
  have h := (same_object_iff_read_alike m e C cap g y.2 y.1 (seatM m g).1).2 eq
  rw [full] at h
  simpa only [← full, Prod.mk.eta] using h

end APFAuditor.Finish296
