/-
name: APFAuditor_for_every_ring_and_turn_one_line_of_nested_contexts_has_allowed_runs_from_the_seat_whose_bills_come_to_that_turns_table
title: For every ring and turn one line of nested contexts has allowed runs from the seat whose bills come to that turn's table
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 288, Closet 77380bd96, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 circleFromPaidTrials: for every ring r and every turn u of size one there is one line of nested contexts, whose loops turn r and leave the other rings, that
 serves all preparations and all questions. At each stage the run from the seat, by way of the first loop to the newest, is allowed, and its score, read
 off its full bill, comes to the table entry of ring r turned by u.
note: The Auditor (288) passes K3, clauses 13 to 24, on the fragment of records 253 and 255, with full capacity at each finite width. No finite stage has every
 turn. Whether K3 is discharged is the author's to say (record 256). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheNewestRunOfEachContextOfALineAndItsScoreReadOffItsBill
import Theorems.Thm_APFAuditor_the_linked_runs_bill_less_half_the_whole_bill_over_its_copies_and_its_reference_is_the_newer_loops_table_entry

set_option autoImplicit false

namespace APFAuditor.Trial288

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

open APFSib.OneContextMadeFiner

variable {n : ℕ} (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)
    (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
theorem circleFromPaidTrials (he : 0 < e) (r : Fin n) (u : Circle) :
    ∃ (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))) (pos : ∀ i, 1 ≤ (S i).length),
    IsOneContextMadeFiner m e C T L S pos ∧
    (∀ k, LoopNum (L k) (S k) ∧ ∃ z : ℂ, turnOf (L k) (S k) = turnOne r z) ∧
    ∀ o p, (∀ k, CtM m e C _ (seatM m _) (newest T S o p k)) ∧
      Tendsto (paidScore T e S L o p) atTop
        (nhds (APFSib.K3OnTheOccupant.table n (turnOne r (u : ℂ)) o p)) := by
  obtain ⟨s,L,S,pos,atU,hs,finer,_⟩ :=
    every_turn_of_a_ring_is_had_by_one_context_made_finer m e C hC T r u
  refine ⟨L,S,pos,finer,fun k => ⟨(hs k).1,(hs k).2.2⟩,?_⟩
  intro o p
  have test := fun k => fromWhole S T hT m e C hC he pos o p (Nat.zero_le k) (Nat.le_refl k) (L k)
  refine ⟨fun k => (test k).1, ?_⟩
  have ct : Continuous (APFSib.K3OnTheOccupant.table n) := LinearMap.continuous_of_finiteDimensional _
  have h := it_settles_there s.1
  rw [settled_one, atU] at h
  have lim : Tendsto (fun k => APFSib.K3OnTheOccupant.table n (doing s.1.1 k) o p)
      atTop (nhds (APFSib.K3OnTheOccupant.table n (turnOne r (u : ℂ)) o p)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((ct.tendsto _).comp h) o) p
  apply lim.congr'
  apply Eventually.of_forall
  intro k
  dsimp only
  rw [(hs k).2.1]
  exact (test k).2.symm

end APFAuditor.Trial288
