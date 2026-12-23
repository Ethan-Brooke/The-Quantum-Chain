/-
name: APFSib_DifferencesOfFamiliesOfRunsAndTheWalkBackOnFormalSums
title: Differences of families of runs, and the walk back on formal sums
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. famDiff: the differences of families of runs, as formal sums.
 2. walkBack: walking back, on formal sums, taking a product to the product the other way round.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.Def_APFSib_StrongEquivalenceOfFamiliesOfRunsFormalSumsOfRunsAndTheTwoNullSpaces
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_strong_equivalence_is_scoring_alike_and_a_congruence_and_completed_records_tell_apart_what_scores_do

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

/-- The differences of families: closed under sums and whole multiples. -/
noncomputable def famDiff (n : ℕ) : AddSubgroup (Formal n) where
  carrier := {Y | ∃ S S' : List (List (RMove n)), Y = fam S - fam S'}
  add_mem' := by
    rintro _ _ ⟨S, S', rfl⟩ ⟨A, A', rfl⟩
    exact ⟨S ++ A, S' ++ A', by rw [fam_append, fam_append]; abel⟩
  zero_mem' := ⟨[], [], by simp⟩
  neg_mem' := by rintro _ ⟨S, S', rfl⟩; exact ⟨S', S, by abel⟩

/-- Walking a run back, on formal sums: it takes a product to the product of the walks back, the other way round. -/
noncomputable def walkBack (n : ℕ) : Formal n →ₐ[ℝ] (Formal n)ᵐᵒᵖ :=
  MonoidAlgebra.lift ℝ _ _ (FreeMonoid.lift fun k : RMove n => MulOpposite.op (run (rundo k)))

end APFSib.K2OnTheOccupant
