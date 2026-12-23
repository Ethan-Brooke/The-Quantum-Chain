/-
name: APFAuditor_AMembersRunPutAtTheContextsWidthTheLaunchOfAFamilyAndAWholePaidRunFromTheSeat
title: A member's run put at the context's width, the launch of a family, and a whole paid run from the seat
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 290, Closet 8be95ca07, auditor/290/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. putAt: a list of holds read at an equal width. launch: prepare every member, then every row's own run.
 2. paidRun: the word runs from the seat with an empty book, draws just the set, leaves every other output unmarked, is allowed, and is billed for the set.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0

set_option autoImplicit false

namespace APFAuditor.Family290

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

open APFSib.K4OnTheOccupant

variable {m n g : ℕ}

def putAt (h : m * n = g) (l : List (Hold (m * n))) : List (Hold g) :=
  h ▸ l

def launch (L : Members n) : List (Hold (rings n L.length)) :=
  [fromSeat (start L)] ++ allRuns L

variable (M : Made) (e : NNReal) (C : ℕ → NNReal)

def paidRun (l : List (Hold g)) (S : Finset (Rd g)) : Prop :=
  (∃ z y : StM M g, z.2 = ∅ ∧
    Executes (stepM M) (after l (Word.nil g)) (seatM M g) z ∧
    Executes (stepM M) (testWord l S) (seatM M g) y ∧ y.2 = S ∧
    ∀ a, a ∉ S → readAgainst (M.outs g y.1) a = false) ∧
  CtM M e C g (seatM M g) ⟨g, testWord l S⟩ ∧
  resource g ⟨g, testWord l S⟩ = S.image recOf ∧
  calibration e g (resource g ⟨g, testWord l S⟩) = e * S.card

variable (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC

end APFAuditor.Family290
