/-
name: APFSib_StrongEquivalenceOfFamiliesOfRunsFormalSumsOfRunsAndTheTwoNullSpaces
title: Strong equivalence of families of runs, formal sums of runs, and the two null spaces
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. through, StrongEq: a family of runs with families before and after it; scoring alike whatever is before and after, and on whichever families.
 2. endsAfter: the ends of a family of preparations after a family of runs.
 3. Formal, runHom, mat, run, fam: formal real sums of runs, their maps, one run, and a family, as formal sums.
 4. formalScore, nullCont, nullScore: the score of a formal sum, and Paper 5's contextual null space and score null space.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.Def_APFSib_ARunAsHoldsWhatRespectsMergingAndTheScoreOfAFamilyOfTestsRunsAndPreparations
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_which_closed_experiments_count_and_the_score_of_a_family_of_them_is_its_bill_less_half_of_the_whole

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

/-- `Un` first, then `S`, then `V`: each member of each, one after another (in a run, the first done is last written). -/
def through (V S Un : List (List (RMove n))) : List (List (RMove n)) :=
  V.flatMap fun v => S.flatMap fun w => Un.map fun u => v ++ w ++ u

/-- **Strong closed-boundary readout equivalence** (Paper 5): the same completed scores after every closed prefix, before
every closed suffix, from every family of preparations to every family of tests. Where one is defined the other is, since
every closed run runs from every preparation (file 1, 1). -/
def StrongEq (eps : ℝ) (T : Outs n → List (Hold n)) (S S' : List (List (RMove n))) : Prop :=
  ∀ (V Un : List (List (RMove n))) (E P : List (Outs n)),
    runScore eps T E (through V S Un) P = runScore eps T E (through V S' Un) P

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

/-- What a family of runs ends in, on a family of preparations. -/
def endsAfter (S : List (List (RMove n))) (P : List (Outs n)) : List (Outs n) :=
  S.flatMap fun w => P.map (doneTo (holdsOf w))

/-- Formal real sums of closed runs, with composition of runs for product. -/
abbrev Formal (n : ℕ) : Type := MonoidAlgebra ℝ (FreeMonoid (RMove n))

noncomputable def runHom (n : ℕ) : FreeMonoid (RMove n) →* Matrix (Fin n) (Fin n) ℂ where
  toFun w := ract w.toList
  map_one' := rfl
  map_mul' _ _ := ract_app _ _

/-- The matrix of a formal sum. -/
noncomputable def mat (n : ℕ) : Formal n →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ := MonoidAlgebra.lift ℝ _ _ (runHom n)

/-- One run, as a formal sum. -/
noncomputable def run (w : List (RMove n)) : Formal n := MonoidAlgebra.of ℝ _ (FreeMonoid.ofList w)

/-- A family of runs side by side, as a formal sum: its members added. -/
noncomputable def fam (S : List (List (RMove n))) : Formal n := (S.map run).sum

/-- The completed score of a formal sum: the scores of its runs, taken linearly. -/
noncomputable def formalScore (e p : Outs n) : Formal n →ₗ[ℝ] ℝ :=
  (eps • twoEnded (phases p) (phases e)).comp (mat n).toLinearMap

/-- Paper 5's contextual null space: the real span of the differences of strongly equivalent families. -/
noncomputable def nullCont : Submodule ℝ (Formal n) :=
  Submodule.span ℝ {X | ∃ S S' : List (List (RMove n)), StrongEq eps T S S' ∧ X = fam S - fam S'}

/-- Paper 5's score null space: what every completed score reads as nought. -/
noncomputable def nullScore : Submodule ℝ (Formal n) := ⨅ e : Outs n, ⨅ p : Outs n, LinearMap.ker (formalScore eps e p)

end APFSib.K2OnTheOccupant
