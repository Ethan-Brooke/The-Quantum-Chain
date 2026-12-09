/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_OneMoveInAnyOrderOfTwoRingsSideBySideNeitherReadingTheOther
title: One move in any order of two rings side by side, neither reading the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-06 08:20 Pacific: "Do it then index", to this seat's offer to type
 one statement: the turns of a knock are in one forced order, and the knocks of two circuits in none. A
 direction; not a ruling. The archive's eightStep is used as it stands.
status: SUPPLIED definition, of this seat's. Nothing is derived from the inputs.
statement: in words. Two of Spencer-Brown's rings, each with its own input, and no lead from either to the
 other.
 1. TurnsSomeOfTwo: one move of the pair in any order. Some markers, at least one, of either ring or of
    both, each one its own ring's step would turn, take the value that step gives them; every other marker
    stays as it is.
note: That neither ring reads the other is the builder's context of two modulators, by his file's part 1.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Modulator

set_option autoImplicit false

namespace APFSib.TwoRings

open LawsOfForm

/-- 1. One move in any order of two rings side by side. -/
def TurnsSomeOfTwo (a b : Bool) (z z' : (Fin 8 → Bool) × (Fin 8 → Bool)) : Prop :=
  z' ≠ z ∧ (∀ i, z'.1 i = z.1 i ∨ z'.1 i = eightStep a z.1 i) ∧
    (∀ i, z'.2 i = z.2 i ∨ z'.2 i = eightStep b z.2 i)

end APFSib.TwoRings
