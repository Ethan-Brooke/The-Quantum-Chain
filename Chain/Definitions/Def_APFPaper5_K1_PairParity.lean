/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_PairParity
title: The sign of a pair of records (minus one once for each opposition), a hold step made of rearranging and reading the other way, the marks a record holds, and a quarter turn on two distinctions
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-13 18:39 HST ("Derive hold answer"), on the question whether a hold
 may turn a single distinction over. Def_APFPaper5_K1_AlignmentCount. Def_APFPaper5_K1_RegionSymmetries.
standing: definitions for a supplied MODEL. None is a declared input.
statement: pairSign S v w is the product over the family of the products of the two sides: one factor of
 minus one for each distinction on which the two records are opposed. holdStep f sigma x rearranges the
 distinctions of x by sigma and then reads the distinctions marked by f the other way. marksOf v is the set
 of marks the record holds: for each distinction, the side it is held on. swap2 exchanges two distinctions;
 firstOnly marks the first; quarter2 exchanges the two and turns the first over.
-/
import Definitions.Def_APFPaper5_K1_AlignmentCount
import Definitions.Def_APFPaper5_K1_RegionSymmetries

set_option autoImplicit false
namespace APFPaper5.K1

/-- Minus one once for each distinction of the family on which the two records are opposed. -/
def pairSign {D : Type*} (S : Finset D) (v w : D → Bool) : ℝ := ∏ d ∈ S, side (v d) * side (w d)

/-- Rearrange the distinctions, then read those marked by `f` the other way. -/
def holdStep {D : Type*} (f : D → Bool) (sigma : D ≃ D) (x : D → Bool) : D → Bool :=
  rename f (rearrange sigma x)

/-- The marks a record holds: each distinction together with the side it is held on. -/
def marksOf {D : Type*} (v : D → Bool) : Set (D × Bool) := {m | v m.1 = m.2}

/-- Two distinctions exchanged. -/
def swap2 : Fin 2 ≃ Fin 2 where
  toFun i := i + 1
  invFun i := i + 1
  left_inv := by intro i; revert i; decide
  right_inv := by intro i; revert i; decide

/-- Marks the first of two distinctions. -/
def firstOnly : Fin 2 → Bool := fun i => decide (i.val = 0)

/-- Exchange the two distinctions and turn the first over. -/
def quarter2 (x : Fin 2 → Bool) : Fin 2 → Bool := holdStep firstOnly swap2 x

end APFPaper5.K1
