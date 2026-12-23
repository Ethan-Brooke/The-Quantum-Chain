/-
name: APFSib_ARunAsHoldsWhatRespectsMergingAndTheScoreOfAFamilyOfTestsRunsAndPreparations
title: A run as holds, what respects merging, and the score of a family of tests, runs and preparations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. holdOf, holdsOf: the knocks and exchanges of a run, as holds.
 2. RespectsMerging: a hold that takes families that read alike to families that read alike.
 3. runNum, endsOf, runScore: the sum of the maps of a family of runs, its ends, and its completed score.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies
import Theorems.Thm_APFSib_K2_clause_9_on_n_rings_the_unit_is_the_certain_effect_every_state_at_a_number_of_size_one_reads_it_as_one_and_it_is_the_only_self_adjoint_effect_read_as_every_states_size
import Definitions.Def_APFSib_AFamilyOfReadingsReadThroughItsOrientedMultiplicityAndTheScoreOfTwoFamiliesMerged
import Theorems.Thm_APFSib_merging_as_families_side_by_side_with_no_record_of_which_was_which_and_K1_as_Paper_5_asks_it_on_the_merged_score_run_on_the_rebuilt_occupant

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (m : Made)

/-- A move of a ring word, as a hold of the rings read. -/
def holdOf : RMove n → Hold n
  | .knock k => ⟨1, fun r => decide (r = k), fun r => decide (r = k)⟩
  | .exch σ => ⟨σ, fun _ => false, fun _ => false⟩

/-- A run's holds, first done first. -/
def holdsOf : List (RMove n) → List (Hold n)
  | [] => []
  | k :: w => holdsOf w ++ [holdOf k]

/-- A hold of all the rings, the reference among them, **respects merging** when families that read alike before it, by
their oriented multiplicities, read alike after it. -/
def RespectsMerging (H : Hold (n + 1)) : Prop :=
  ∀ P P' : List (Outs (n + 1)), (∀ i, oriented (P.map readAgainst) i = oriented (P'.map readAgainst) i) →
    ∀ i, oriented (P.map fun o => readAgainst (H.act o)) i = oriented (P'.map fun o => readAgainst (H.act o)) i

/-- The number of a family of runs drawn side by side: the sum of its members' matrices. -/
noncomputable def runNum (S : List (List (RMove n))) : Matrix (Fin n) (Fin n) ℂ := (S.map ract).sum

/-- The ends of completed experiments: each preparation of `P`, each run of `S`, each test of `E`. -/
def endsOf (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) : List (Outs n) :=
  E.flatMap fun e => S.flatMap fun w => P.map fun p => doneTo (holdsOf w ++ T e) p

/-- **The completed score of a family of closed runs,** between a family of preparations and a family of tests: the ends
read as one family, through oriented multiplicity alone, by the rule that K1's score has. -/
noncomputable def runScore (eps : ℝ) (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n)))
    (P : List (Outs n)) : ℝ := familyReading eps (endsOf T E S P)

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFSib.K2OnTheOccupant
