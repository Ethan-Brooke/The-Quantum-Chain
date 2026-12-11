/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_RunsOfRingKnocksAndRingExchangesOnNRingsTheirMatrixAndOneRingPerColumn
title: Runs of ring knocks and ring exchanges on n rings, their matrix, and "one ring per column"
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 19:09 Pacific: "proceed" (MSG sib 293: a second seat on
 side pass 15). Builder 231 asked whether any move of pass 15 mixes rings; this row answers it. Imported: side pass 15
 (D, P; carried beside this row) and side pass 13's T (row 563).
status: SUPPLIED definition. Nothing here is an input.
statement: RMove: knock ring k, or exchange the rings by sigma. rmat: its matrix (D k or P sigma). ract: a run's matrix,
 the head done last. OneRingPerColumn: each column of a matrix has at most one nonzero entry.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OnTheChainsContextsOfNHeldRingsKnockingOneRingExchangingRingsTheNumberReadInTheComplexNumbersTheirMatricesAndTheRealAlgebraTheyGenerate

set_option autoImplicit false

namespace APFOccupant.RingWordsSpread

open APFOccupant.RingWords Matrix

variable {n : ℕ}

/-- A move of a ring word: knock one ring, or exchange the rings by a permutation. -/
inductive RMove (n : ℕ) where
  | knock (k : Fin n)
  | exch (σ : Equiv.Perm (Fin n))

/-- A move's matrix (side pass 15's D and P). -/
noncomputable def rmat : RMove n → Matrix (Fin n) (Fin n) ℂ
  | .knock k => D k
  | .exch σ => P σ

/-- A run's matrix, the head done last (as side pass 14). -/
noncomputable def ract : List (RMove n) → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | m :: w => rmat m * ract w

/-- Each column has at most one nonzero entry: a number on one ring alone goes to a number on one ring alone. -/
def OneRingPerColumn (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ j a b : Fin n, M a j ≠ 0 → M b j ≠ 0 → a = b

end APFOccupant.RingWordsSpread
