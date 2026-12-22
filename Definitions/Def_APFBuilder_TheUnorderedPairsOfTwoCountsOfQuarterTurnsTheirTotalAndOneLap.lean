/-
name: APFBuilder_TheUnorderedPairsOfTwoCountsOfQuarterTurnsTheirTotalAndOneLap
title: The unordered pairs of two counts of quarter turns, their total, and one lap
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Q: a count of quarter turns, round four. total, spread: the sum, and the difference up to its sign, of an unordered pair.
 2. lap: both members turned twice.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Builder.Fold571

/-- A member's count of quarter turns. -/
abbrev Q := ZMod 4

/-- The total, read on the folded strip. -/
def total : Sym2 Q → Q := Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩

/-- The difference up to sign, read on the folded strip. -/
def spread : Sym2 Q → Finset Q :=
  Sym2.lift ⟨fun a b => ({b - a, a - b} : Finset Q), fun _ _ => Finset.pair_comm _ _⟩

/-- One lap along the strip: both members turned twice, so the total goes once round. -/
def lap : Sym2 Q → Sym2 Q := Sym2.map (· + 2)

end Builder.Fold571
