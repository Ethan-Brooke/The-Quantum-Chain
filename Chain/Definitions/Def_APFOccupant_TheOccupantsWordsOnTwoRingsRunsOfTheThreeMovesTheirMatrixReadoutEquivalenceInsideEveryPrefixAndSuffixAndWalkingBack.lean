/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 14, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 18:45; not gated, not reviewed).
name: APFOccupant_TheOccupantsWordsOnTwoRingsRunsOfTheThreeMovesTheirMatrixReadoutEquivalenceInsideEveryPrefixAndSuffixAndWalkingBack
title: The occupant's words on two rings: runs of the three moves, their matrix, readout equivalence inside every
 prefix and suffix, and walking back
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 14 (package sha256 b13b92e653ae1874e508f6059388ad4c1c12f998db0513083bb338d6eae621d6; theorem file sha256 78b020c2f21825c705c34cf40c78aada72bc75ca8f302d3d30a68840bdf99cf6). Carried on the author
 to this seat, 2026-12-09 18:39 Pacific: "proceed", after this seat named Sib's side passes 13 and 14 as next here.
status: SUPPLIED definition. Nothing here is an input.
statement: Move: knock ring 0, knock ring 1, turn the headings. A word is a list of moves, the head done last; act is its
 matrix. ReadoutEq: the same number out, inside every prefix and suffix, at every number in (the readout is the
 number itself, call 8). undo: a move done three times. walkBack: the moves in reverse order, each undone.
note: Her definitions, moved here unchanged so that the master's theorem file holds no definition. The name ReadoutEq
 repeats its namespace; the linter for that is set off here, and the name is kept as hers.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OnTwoRingsThePlacesNumberReadInTheComplexNumbersTheMatricesOfKnockingRing0KnockingRing1AndTurningTheHeadingsAndTheRealAlgebraTheyGenerate

set_option autoImplicit false
set_option linter.dupNamespace false

namespace APFOccupant.ReadoutEq

open Matrix Complex APFOccupant.Readout

/-- The three moves. -/
inductive Move | k0 | k1 | t
  deriving DecidableEq

def mat : Move → Matrix (Fin 2) (Fin 2) ℂ
  | .k0 => K0
  | .k1 => K1
  | .t => T

/-- A word is a run of moves; the head is done last. -/
abbrev Word := List Move

def act : Word → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | m :: w => mat m * act w

/-- K2's readout equivalence, with the readout the number itself: the same number out, inside every prefix `p`
(done first) and every suffix `s` (done last), at every number in. -/
def ReadoutEq (w w' : Word) : Prop :=
  ∀ (s p : Word) (u v : GaussianInt), act (s ++ w ++ p) *ᵥ toC u v = act (s ++ w' ++ p) *ᵥ toC u v

/-- Each move undone: the move done three times. -/
def undo (m : Move) : Word := [m, m, m]

/-- Walking a run back: the moves in reverse order, each undone. -/
def walkBack : Word → Word
  | [] => []
  | m :: w => walkBack w ++ undo m

end APFOccupant.ReadoutEq
