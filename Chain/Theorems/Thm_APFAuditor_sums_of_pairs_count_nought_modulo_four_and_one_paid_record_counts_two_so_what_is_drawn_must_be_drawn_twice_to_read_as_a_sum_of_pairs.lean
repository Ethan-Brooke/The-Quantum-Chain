/-
name: APFAuditor_sums_of_pairs_count_nought_modulo_four_and_one_paid_record_counts_two_so_what_is_drawn_must_be_drawn_twice_to_read_as_a_sum_of_pairs
title: Sums of pairs count nought modulo four and one paid record counts two, so what is drawn must be drawn twice to read as a sum of pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 290, Closet 8be95ca07, auditor/290/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 In a context of two times two held rings. total: the signed counts of the four rings, added.
 1. invariant: for every finite list of pairs the total is 0 modulo 4.
 2. sharp: one reading with a single marked output is reached from the seat in one whole paid run, with one record. No finite list of pairs has its signed
    counts. Drawn twice, some finite list of pairs has them.
note: The Auditor: the doubling in Sib's row 4268, whatever_it_holds_is_a_sum_of_pairs, is needed. The doubled equality is of signed counts, and not of paid
 histories. Said without the doubling, that every held state is a sum of pairs is false here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheSignedCountsOfFourRingsAddedAndAReadingWithOneMarkedOutput
import Theorems.Thm_APFAuditor_the_old_family_and_both_orders_of_two_members_runs_on_it_are_whole_paid_experiments_and_each_member_acts_by_one_run_at_every_index_of_the_other
import Definitions.Def_APFAuditor_AMembersRunPutAtTheContextsWidthTheLaunchOfAFamilyAndAWholePaidRunFromTheSeat

set_option autoImplicit false

namespace APFAuditor.Parity290

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

open APFSib.K4OnTheOccupant

variable {m n g : ℕ}

theorem covers (a : Outs 2) :
    a = bits (a (0,false)) (a (0,true)) (a (1,false)) (a (1,true)) := by
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

theorem single (a b : Outs 2) : total (oriented [across a b]) % 4 = 0 := by
  have all : ∀ i j k l r s t u : Bool,
      total (oriented [across (bits i j k l) (bits r s t u)]) % 4 = 0 := by decide +kernel
  rw [covers a, covers b]
  apply all

theorem invariant (L : List (Outs 2 × Outs 2)) :
    total (oriented (L.map fun p => across p.1 p.2)) % 4 = 0 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    let Q := L.map fun p => across p.1 p.2
    have add : total (oriented ([across p.1 p.2] ++ Q)) =
        total (oriented [across p.1 p.2]) + total (oriented Q) := by
      have aux (i : Rd (2*2)) : oriented ([across p.1 p.2] ++ Q) i =
          oriented [across p.1 p.2] i + oriented Q i := by simp [oriented]
      simp only [total, corner, aux]
      ring
    change total (oriented ([across p.1 p.2] ++ Q)) % 4 = 0
    rw [add, Int.add_emod, single, show total (oriented Q) % 4 = 0 from ih]
    decide

/-- The singleton is reachable on the same fragment. It has a positive record.
    The doubled equality is about oriented counts, not paid histories. -/
theorem sharp (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) :
    Family290.paidRun M e C [fromSeat point] (marked point) ∧
    (marked point).card = 1 ∧
    (¬ ∃ L : List (Outs 2 × Outs 2), ∀ i,
        oriented [point] i = oriented (L.map fun p => across p.1 p.2) i) ∧
    ∃ L : List (Outs 2 × Outs 2), ∀ i,
        oriented ([point] ++ [point]) i = oriented (L.map fun p => across p.1 p.2) i := by
  refine ⟨Family290.run M e C hC _ _ (every_reading_is_reached_from_the_seat point),
          ?_, ?_, whatever_it_holds_is_a_sum_of_pairs [point]⟩
  · decide +kernel
  · rintro ⟨L,h⟩
    have t := invariant L
    rw [← funext h] at t
    exact (by decide +kernel : total (oriented [point]) % 4 ≠ 0) t

end APFAuditor.Parity290
