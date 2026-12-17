/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_TheOccupantsFragmentOnNRingsItsStatesNumbersOfSizeOneItsEffectsTheReadoutAlgebrasMembersEveryStateReadsBetweenNoughtAndItsSizeAndItsWeightTheStatesReading
title: The occupant's fragment on n rings: its states, numbers of size one; its effects, the readout algebra's
 self-adjoint members every state reads between nought and its size; its measurements, finitely many effects
 summing to the unit; and its weight, the state's reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:37 Pacific: "Yes", to this seat's question of 19:36: "Should I type the
 join from the thirteen ends into the far end and have the builder count what it takes?" The far end as typed
 (Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs, 28 November): a
 fragment's states, effects, measurements and weight. The K2 readout layer on n rings (K2 readout pass 1, 10
 December): the state at a number and its reading. The readout algebra Gen n (side pass 15, 9 December).
status: SUPPLIED definitions. The typing choice: the fragment is the one the K2 ends of record read. Its states
 are the numbers of size one (clause 9's states), its effects the self-adjoint members of the readout algebra
 that every state reads between nought and its own size (clause 11's effects), its measurements finitely many
 effects summing to the unit (clause 11's measurements), and its weight the state's reading of the effect.
 No mixture of numbers is a state here.
statement: in words. OccSt n: a number on n rings whose state reads the unit as one. OccEf n: a matrix in the
 readout algebra, equal to its conjugate transpose, that every state reads at least nought and at most its
 reading of the unit. OccMs n: a count k and k effects whose matrices sum to the unit. occupantFragment n: the
 far end's fragment with these states, effects and measurements, each measurement's outcomes its k places, and
 the weight of an effect on a state the state's reading of the effect's matrix. complexForm x: the matrix M
 read as x* M x, complex-linear; its real part is the state's reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
 probability.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFOccupant_OnTheChainsContextsOfNHeldRingsKnockingOneRingExchangingRingsTheNumberReadInTheComplexNumbersTheirMatricesAndTheRealAlgebraTheyGenerate
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs

set_option autoImplicit false

namespace APFSib.TheFarEndAtTheEnds

open APFTarget APFSib.K2Readout APFOccupant.RingWords Matrix

variable {n : ℕ}

/-- A state of the occupant on `n` rings: a number whose state reads the unit as one. -/
abbrev OccSt (n : ℕ) : Type := {x : Fin n → ℂ // state x 1 = 1}

/-- An effect of the occupant on `n` rings: a self-adjoint member of the readout algebra that every state reads
at least nought and at most its reading of the unit. -/
abbrev OccEf (n : ℕ) : Type :=
  {E : Matrix (Fin n) (Fin n) ℂ // E ∈ Gen n ∧ Eᴴ = E ∧ ∀ y, 0 ≤ state y E ∧ state y E ≤ state y 1}

/-- A measurement of the occupant on `n` rings: a count `k` and `k` effects whose matrices sum to the unit. -/
abbrev OccMs (n : ℕ) : Type := Σ k : ℕ, {E : Fin k → OccEf n // ∑ i, (E i).1 = 1}

/-- The occupant's fragment on `n` rings, as the far end asks for a fragment. -/
noncomputable def occupantFragment (n : ℕ) : Fragment where
  St := OccSt n
  Ef := OccEf n
  Ms := OccMs n
  Out := fun m => Fin m.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => m.2.1 o
  weight := fun s x => state s.1 x.1

/-- The complex form of a matrix at a number `x`: `x* M x`, complex-linear in the matrix. Its real part is
the state's reading. -/
noncomputable def complexForm (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun M := star x ⬝ᵥ (M *ᵥ x)
  map_add' M N := by simp [add_mulVec, dotProduct_add]
  map_smul' c M := by simp [smul_mulVec, dotProduct_smul]

end APFSib.TheFarEndAtTheEnds
