/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 13, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 18:45; not gated, not reviewed).
name: APFOccupant_OnTwoRingsThePlacesNumberReadInTheComplexNumbersTheMatricesOfKnockingRing0KnockingRing1AndTurningTheHeadingsAndTheRealAlgebraTheyGenerate
title: On two rings: the place's number read in the complex numbers; the matrices of knocking ring 0, knocking
 ring 1 and turning the headings; and the real algebra they generate
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 13 (package sha256 a5fca917e5e538532ed9024430ebfe81e028b499d2a63033d095f3133c85a28e; theorem file sha256 f05864412f0c3c13d26cd43a7244289b2cb5d7ed2d01fe92ef17caf41c55dc0d). Carried on the author
 to this seat, 2026-12-09 18:39 Pacific: "proceed", after this seat named Sib's side passes 13 and 14 as next here.
status: SUPPLIED definition. Nothing here is an input.
statement: toC reads one Gaussian number per ring (row 551's Two) as a pair of complex numbers. K0, K1 and T are the
 matrices of knock0, knock1 and turnHeadings (row 551; record 144). Gen is the real algebra they generate.
note: Her definitions, moved here unchanged so that the master's theorem file holds no definition.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.Readout

open Matrix Complex

/-- The number at a place on two rings, read in the complex numbers. -/
def toC (u v : GaussianInt) : Fin 2 → ℂ := ![(u : ℂ), (v : ℂ)]

/-- Knock ring 0 alone. -/
def K0 : Matrix (Fin 2) (Fin 2) ℂ := !![I, 0; 0, 1]

/-- Knock ring 1 alone. -/
def K1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]

/-- Turn the headings: heading 0 to heading 1, heading 1 to heading 0 reversed. -/
def T : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The real algebra the three words generate. -/
abbrev Gen : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Algebra.adjoin ℝ {K0, K1, T}

end APFOccupant.Readout
