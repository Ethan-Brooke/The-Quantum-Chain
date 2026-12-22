/-
name: APFSib_TheEffectOfARunWhatIsReturnedTheStateOfAFamilyOfPreparationsAndItsDensity
title: The effect of a run, what is returned, the state of a family of preparations, and its density
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet f32bce58c, 22 December 2026, on the author's words to her: 09:20 "Let's move on to k2 - what is required to discharge k2" and 09:24
 "Yes, we should be able to prove that, proceed and try to close all of it"; research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. effect, effectOf: the effect of a run, and of a family of runs.
 2. Prep, stateOf, returned: a family of preparations whose number is not nought, its state, and the number returned.
 3. density, stateOfMany, densityOfMany: the density of a state, and the mean of several states and of their densities.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.Def_APFSib_DifferencesOfFamiliesOfRunsAndTheWalkBackOnFormalSums
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_two_null_spaces_are_equal_with_families_and_the_full_readout_quotient_is_every_complex_map

set_option autoImplicit false

namespace APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ}

/-- The effect of one run: half the unit and half the run's self-adjoint part. -/
noncomputable def effect (w : List (RMove n)) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • 1 + (1 / 4 : ℝ) • (ract w + (ract w)ᴴ)

/-- The effect of a family of runs side by side: the mean of its members'. -/
noncomputable def effectOf (S : List (List (RMove n))) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • 1 + (1 / (4 * S.length) : ℝ) • (runNum S + (runNum S)ᴴ)

/-- A family of preparations that does not come to nothing. -/
abbrev Prep (n : ℕ) : Type := {P : List (Outs n) // famNum P ≠ 0}

/-- The state of a family of preparations: its two-ended score with itself, over its size. -/
noncomputable def stateOf (P : Prep n) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
  (twoEnded (famNum P.1) (famNum P.1) 1)⁻¹ • twoEnded (famNum P.1) (famNum P.1)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

/-- **What a family of preparations returns to a family of runs:** half, and half of what the completed experiment scores
when the runs come between, over what it scores when nothing does. -/
noncomputable def returned (P : List (Outs n)) (S : List (List (RMove n))) : ℝ :=
  1 / 2 + runScore eps T P S P / (2 * S.length * runScore eps T P [[]] P)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

/-- The density of a family of preparations. -/
noncomputable def density (P : Prep n) : Matrix (Fin n) (Fin n) ℂ :=
  (twoEnded (famNum P.1) (famNum P.1) 1)⁻¹ • vecMulVec (famNum P.1) (star (famNum P.1))

/-- The state of several families of preparations with the record kept of which it was: the mean of theirs. -/
noncomputable def stateOfMany (L : List (Prep n)) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ := (1 / L.length : ℝ) • (L.map stateOf).sum

noncomputable def densityOfMany (L : List (Prep n)) : Matrix (Fin n) (Fin n) ℂ := (1 / L.length : ℝ) • (L.map density).sum

end APFSib.K2OnTheOccupant
