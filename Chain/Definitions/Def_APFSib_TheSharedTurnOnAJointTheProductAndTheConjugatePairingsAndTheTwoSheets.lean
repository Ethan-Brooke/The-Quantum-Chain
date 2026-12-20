/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheSharedTurnOnAJointTheProductAndTheConjugatePairingsAndTheTwoSheets
title: The shared turn on a joint, the product and the conjugate pairings, and the two sheets
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (07:30, "can you fit them together into a derivation that removes a call?"; 07:35, "Yes", to
 building the P10 derivation as a packet). P10, the ruling of 20 November 00:55, with its gloss in inputs diff
 version 6. The commutant of the knock (rows 3526 and 3538). Record 152 (a family of two ring contexts read through
 its joint ways); record 200 (one orientation in every occupant); P9 (one two-part number at a place).
status: definitions only.
statement: Supplied definitions. Two members' numbers are Gaussian integers; their joint is read through a pairing,
 additive in each member.
 1. ShareTheTurn B: a quarter turn of what the first holds and a quarter turn of what the second holds are the same
    change of what the two hold together (P10's gloss).
 2. productPairing: the joint as the product of the two numbers.
 3. conjPairing: the joint as the first number times the conjugate of the second.
 4. twoSheets: the joint holding both, product and conjugate: two planes, not one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSpanOfK1sFourRestsTheKnockOnTalliesAndTheirGaussianReading

set_option autoImplicit false

namespace APFSib.SharedTurn

open APFSib.Commutant

/-- 1. P10's gloss: the two quarter turns are one change of the joint. -/
def ShareTheTurn {V : Type} [AddCommGroup V] (B : GaussianInt →+ GaussianInt →+ V) : Prop :=
  ∀ z w, B (turnI * z) w = B z (turnI * w)

/-- 2. The joint as the product of the two numbers. -/
def productPairing : GaussianInt →+ GaussianInt →+ GaussianInt := AddMonoidHom.mul

/-- 3. The joint as the first number times the conjugate of the second. -/
def conjPairing : GaussianInt →+ GaussianInt →+ GaussianInt where
  toFun z := (AddMonoidHom.mulLeft z).comp mirrorMap
  map_zero' := by ext w <;> simp
  map_add' a b := by ext w <;> simp [add_mul]

/-- 4. The joint holding both sheets, product and conjugate. -/
def twoSheets : GaussianInt →+ GaussianInt →+ GaussianInt × GaussianInt where
  toFun z := (productPairing z).prod (conjPairing z)
  map_zero' := by ext w <;> simp
  map_add' a b := by ext w <;> simp

end APFSib.SharedTurn
