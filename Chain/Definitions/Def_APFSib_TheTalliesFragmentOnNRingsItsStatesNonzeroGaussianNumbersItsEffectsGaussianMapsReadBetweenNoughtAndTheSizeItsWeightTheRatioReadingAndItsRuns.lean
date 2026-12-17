/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_TheTalliesFragmentOnNRingsItsStatesNonzeroGaussianNumbersItsEffectsGaussianMapsReadBetweenNoughtAndTheSizeItsWeightTheRatioReadingAndItsRuns
title: The tallies' fragment on n rings: its states, nonzero numbers of Gaussian integers; its effects, self-adjoint
 maps of Gaussian integers every state reads between nought and its size; its weight, the ratio reading; and its
 runs as its processes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:55 Pacific: "yes proceed", to this seat's question of 19:55: "Should I try
 the tally route, to see whether the far end can stand without record 165?" Builder 487 §3: can the far end be fed
 from the tallies' K2 end (row 2283) instead of the n-ring ends? The far end as typed (28 November). K2 on tallies
 (Sib, 12 December): readZ, sizeZ, readQ and ractZ, which use none of the master's twoEnded, state or scores.
status: SUPPLIED definitions. The typing choice: the fragment is the one K2's ends on tallies read. Its states are
 the nonzero numbers of Gaussian integers, its effects the self-adjoint maps of Gaussian integers that every state
 reads between nought and its size, its measurements finitely many effects summing to the unit, its weight the
 ratio reading (record 181: a number is read up to a common scale), and its processes the runs. None of these
 definitions uses the master's twoEnded, state or scores.
statement: in words. TalSt n: a nonzero number of Gaussian integers on n rings. TalEf n: a self-adjoint map of
 Gaussian integers that every state reads at least nought and at most its size. TalMs n: a count k and k effects
 summing to the unit. tallyFragment n: the far end's fragment with these, the weight being the ratio reading. toC x:
 the number read in the complex numbers. tallyForm x: a complex matrix read as x* M x over the size of x.
 tallyProcesses n: the runs, a run acting on a state's number by its map; a run's map keeps a number nonzero, since
 it is unitary (K2 on tallies, ractZ_unitary).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
 probability.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Theorems.Thm_APFSib_K2_on_tallies_over_the_gaussian_integers_K2s_ends_restated_without_the_masters_two_ended_score_state_or_scores_runs_told_apart_the_order_and_the_soundness_read_on_tallies

set_option autoImplicit false

namespace APFSib.TheFarEndOnTallies

open APFTarget APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix

variable {n : ℕ}

/-- A state of the tallies' fragment on `n` rings: a nonzero number of Gaussian integers. -/
abbrev TalSt (n : ℕ) : Type := {x : Fin n → GaussianInt // x ≠ 0}

/-- An effect: a self-adjoint map of Gaussian integers that every state reads at least nought and at most its
size. -/
abbrev TalEf (n : ℕ) : Type :=
  {E : Matrix (Fin n) (Fin n) GaussianInt // Eᴴ = E ∧ ∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x}

/-- A measurement: a count `k` and `k` effects summing to the unit. -/
abbrev TalMs (n : ℕ) : Type := Σ k : ℕ, {E : Fin k → TalEf n // ∑ i, (E i).1 = 1}

/-- The tallies' fragment on `n` rings, as the far end asks for a fragment. Its weight is the ratio reading. -/
noncomputable def tallyFragment (n : ℕ) : Fragment where
  St := TalSt n
  Ef := TalEf n
  Ms := TalMs n
  Out := fun m => Fin m.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => m.2.1 o
  weight := fun s x => (readQ s.1 x.1 : ℝ)

/-- A number of Gaussian integers read in the complex numbers. -/
noncomputable def toC (x : Fin n → GaussianInt) : Fin n → ℂ := GaussianInt.toComplex ∘ x

/-- A complex matrix read at a number of Gaussian integers: `x* M x` over the size of `x`. -/
noncomputable def tallyForm (x : Fin n → GaussianInt) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun M := (star (toC x) ⬝ᵥ (M *ᵥ toC x)) / (sizeZ x : ℂ)
  map_add' M N := by simp [add_mulVec, dotProduct_add, add_div]
  map_smul' c M := by simp [smul_mulVec, dotProduct_smul, mul_div_assoc]

/-- The processes of the tallies' fragment: the runs, each acting on a state's number by its map. -/
noncomputable def tallyProcesses (n : ℕ) : Processes (tallyFragment n) where
  Pr := List (RMove n)
  act w s := ⟨ractZ w *ᵥ s.1, fun h => s.2 (by
    have h2 := congrArg (fun v => (ractZ w)ᴴ *ᵥ v) h
    simpa [mulVec_mulVec, ractZ_unitary] using h2)⟩

end APFSib.TheFarEndOnTallies
