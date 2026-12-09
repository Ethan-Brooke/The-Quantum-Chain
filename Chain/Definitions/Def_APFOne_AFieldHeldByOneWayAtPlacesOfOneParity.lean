/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 344, 2026-12-02; not gated, not reviewed)
name: APFOne_AFieldHeldByOneWayAtPlacesOfOneParity
title: A field held by one way at places of one parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 14:04 Pacific: "Proceed". The one world
 (Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld) and its grid's field
 (APFPaper6.TwoWaysGrid.JField). The parity of a place is the parity of the sum of its three coordinates; a
 tick on an axis moves every part one place along that axis, so it changes that parity.
status: SUPPLIED. Definitions only.
statement: the definitions.
 OneFirst F: there is a whole number b such that wherever F is not nought, the first way's place has
 coordinates whose sum with b is even. OneSecond F: the same for the second way's place. OneWay F: OneFirst F or
 OneSecond F.
note: These are readings of a field, not choices of a field. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.OneParity

/-- Wherever the field is not nought, the first way's place has one parity. -/
def OneFirst (F : JField) : Prop := ∃ b : ℤ, ∀ p q : V3, F p q ≠ zeroJ → Even (p.x + p.y + p.z + b)

/-- Wherever the field is not nought, the second way's place has one parity. -/
def OneSecond (F : JField) : Prop := ∃ b : ℤ, ∀ p q : V3, F p q ≠ zeroJ → Even (q.x + q.y + q.z + b)

/-- The field is held by one way at places of one parity. -/
def OneWay (F : JField) : Prop := OneFirst F ∨ OneSecond F

end APFOne.OneParity
