/-
name: APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings
title: Three at one place, the last two joined first, and what two hold as held rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. threeR: what three hold, the last two joined first. NoFirstToJoin: how neighbours stand is the same either way.
 2. TurnsHeldRings: a turn of either is a turn of every ring of what they hold. ring: one ring of it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatOneOccupantsTurnSaysOfAnothersARuleForTwoAndTheSameRulePutToThree
import Theorems.Thm_APFSib_one_liar_is_the_quarter_turn_and_one_rule_for_what_two_hold_put_to_three_is_the_same_way_round

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace APFSib.Joining

open APFSib.Liar

/-- Three at one place, the last two joined first. (`three` has the first two joined first.) -/
def threeR (B : GaussianInt →+ GaussianInt →+ GaussianInt) (z w u : GaussianInt) : GaussianInt := B z (B w u)

/-- Which two joined first is no fact of the place: how neighbours stand among three is the same either way. -/
def NoFirstToJoin (B : GaussianInt →+ GaussianInt →+ GaussianInt) : Prop :=
  (∀ r, (∀ u, Stand r fun z w => three B z w u) → ∀ u, Stand r fun z w => threeR B z w u) ∧
    ∀ r, (∀ z, Stand r fun w u => three B z w u) → ∀ z, Stand r fun w u => threeR B z w u

section Rings

variable {n : ℕ}

/-- A turn of either is a turn of what they hold: the common knock of its rings, every ring turned the same way,
or its reverse. -/
def TurnsHeldRings (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) : Prop :=
  ((∀ z w k, B (i * z) w k = i * B z w k) ∨ ∀ z w k, B (i * z) w k = -(i * B z w k)) ∧
    ((∀ z w k, B z (i * w) k = i * B z w k) ∨ ∀ z w k, B z (i * w) k = -(i * B z w k))

/-- One ring of what they hold. -/
def ring (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (k : Fin n) :
    GaussianInt →+ GaussianInt →+ GaussianInt :=
  (AddMonoidHom.compHom (Pi.evalAddMonoidHom (fun _ : Fin n => GaussianInt) k)).comp B

end Rings

end APFSib.Joining
