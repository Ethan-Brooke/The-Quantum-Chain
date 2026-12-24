/-
name: APFSib_AFamilyOfStepsThatLeavesAContextOnePiece
title: A family of steps that leaves a context one piece
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: OnePieceFor. Said of tables on the outputs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace APFSib.EnoughHolds

open Matrix

variable {ι S : Type*} [Group ι] [Fintype S] [DecidableEq S]

/-- A family of steps, one after another and each with its way back, as tables on the outputs. It is one piece if a table alike both
ways that every step of the family leaves as it was is only a number. -/
def OnePieceFor (φ : ι →* Matrix S S ℝ) : Prop :=
  ∀ A : Matrix S S ℝ, Aᵀ = A → (∀ g, φ g * A = A * φ g) → ∃ c : ℝ, A = c • 1

variable (φ : ι →* Matrix S S ℝ) (ho : ∀ g, φ g⁻¹ = (φ g)ᵀ)

variable (K : Matrix S S ℝ) (hK : ∃ k, φ k = K) (hKt : Kᵀ = -K) (hKK : K * K = -1) (hc : ∀ g, φ g * K = K * φ g)

variable [Fintype ι]

end APFSib.EnoughHolds
