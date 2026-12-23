/-
name: APFSib_AFamilyOfReadingsReadThroughItsOrientedMultiplicityAndTheScoreOfTwoFamiliesMerged
title: A family of readings read through its oriented multiplicity, and the score of two families merged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 22 December 2026, 08:50 Pacific (Closet b482ae941), on the author's word to Sib of 08:38 Pacific: "Yes - let's finish k1"; research,
 carried by the builder under record 196.
status: definitions only.
statement: in words.
 1. oriented: at each output, how many members read marked less how many read unmarked. familyReading: half of the cost for each that is left.
 2. ends: each test of one family run on each preparation of the other. mergedOn: those ends read as one family.
 3. Bare, reads, mergedScore: on the rebuilt occupant, the states with no record kept, what they read, and their merged score.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CompletedRunsOnAnOccupantWhatTwoReadingsHaveAlikeATestOfAnObjectAndTheRunThatDrawsWhatReadsMarked
import Theorems.Thm_APFSib_each_score_of_a_test_with_a_preparation_is_the_bill_of_one_completed_run_on_the_occupants_own_context_less_half_of_the_whole_bill

set_option autoImplicit false

namespace APFSib.K1Experiments

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

/-- The oriented multiplicity of a listed output in a family of readings: how many members read marked there, less how
many read unmarked. -/
def oriented (L : List (Outs n)) (i : Rd n) : ℤ := (L.map fun o => if o i then (1 : ℤ) else -1).sum

/-- What a family pays at the end, read through its oriented multiplicity alone: half of `eps` for each mark that is
left once each mark drawn beside its reverse is gone. -/
noncomputable def familyReading (eps : ℝ) (L : List (Outs n)) : ℝ := eps * (∑ i, (oriented L i : ℝ)) / 2

/-- The ends of the runs of a family of tests on a family of preparations: each test, on each preparation. -/
def ends (T : Outs n → List (Hold n)) (E P : List (Outs n)) : List (Outs n) := E.flatMap fun e => P.map (doneTo (T e))

section Any

variable {Q : Type*}

/-- **The merged score:** each test of the family `E` run on each preparation of the family `P`, and the ends read as one
family, through oriented multiplicity alone. `rd` is what an object's listed outputs read. -/
noncomputable def mergedOn (rd : Q → Outs n) (c : ℝ) (T : Outs n → List (Hold n)) (E P : List Q) : ℝ :=
  familyReading c (ends T (E.map rd) (P.map rd))

end Any

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- A completed preparation, or a completed test by its own object: a state of the context with no record kept. -/
abbrev Bare (n : ℕ) : Type := {x : StM m n // x.2 = ∅}

/-- What a state's listed outputs read. -/
def reads (x : Bare m n) : Outs n := readAgainst (m.outs n x.1.1)

/-- The merged score on the rebuilt occupant. -/
noncomputable abbrev mergedScore (T : Outs n → List (Hold n)) : List (Bare m n) → List (Bare m n) → ℝ :=
  mergedOn (reads m) (eps : ℝ) T

end APFSib.K1Experiments
