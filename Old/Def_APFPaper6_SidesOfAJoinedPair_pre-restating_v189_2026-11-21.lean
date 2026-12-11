/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_SidesOfAJoinedPair
title: The eight parts of a joined pair, the side each part is on, the turn in place with no cycle, and the table whose form is the weight
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JoinedHands (pass 77). The pull-back seat's Def_APFPaper5_K2_Hold and
 Def_APFPaper5_K2_HoldScore (its bundle v53, read first; carried into this tree with their bytes unchanged).
 The author's "Proceed." of 2026-11-19 19:32 HST, on row B of the world ledger.
status: SUPPLIED. The reading "the side of a distinction is the sign of a part of the number held" is this
 seat's, put in to test whether the turn in place is a hold as the spine path's K2 defines one. Nothing
 here is derived from a declared input or from a ruling. A part that is nought is on neither side, so the
 states here are the joined pairs with no part nought. The table of the weight is this seat's choice of a
 table; K1's table of the grid world is not built (row C of the world ledger).
statement: pairPart i gives the i-th of the eight parts of a joined pair: four of the wave's number, then
 four of the partner's. pairTurnInPlace is joinPair with c = 0, s = 1 and no cycle: the full quarter turn in
 place. partTurn is joinPair with c = 1, s = 1 and no cycle: a turn half way to it, not rescaled.
 EveryPartOnASide says no part is nought. SidedPair is the joined pairs with every part on a side.
 sideOfPart i reads whether the i-th part is above nought. turnSided is the turn in place on such pairs.
 turnPerm sends the i-th part to the (7 - i)-th. turnFlip marks the parts the turn turns over.
 weightTable has 1 where the two parts are the same and 0 elsewhere. partsReal reads the eight parts as
 real numbers.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The eight parts of a joined pair: four of the wave's number, then four of its partner's. -/
def pairPart (i : Fin 8) (ψ : Num4 × Num4) : ℤ :=
  ![ψ.1.r, ψ.1.x, ψ.1.y, ψ.1.z, ψ.2.r, ψ.2.x, ψ.2.y, ψ.2.z] i

/-- The full quarter turn in place, with no cycle. -/
def pairTurnInPlace (ψ : Num4 × Num4) : Num4 × Num4 :=
  joinPair 0 1 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ

/-- A turn half way to the quarter turn, with no cycle. Not rescaled. -/
def partTurn (ψ : Num4 × Num4) : Num4 × Num4 :=
  joinPair 1 1 ⟨1, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ ψ

/-- Every part is on one side or the other: none is nought. -/
def EveryPartOnASide (ψ : Num4 × Num4) : Prop :=
  ψ.1.r ≠ 0 ∧ ψ.1.x ≠ 0 ∧ ψ.1.y ≠ 0 ∧ ψ.1.z ≠ 0 ∧ ψ.2.r ≠ 0 ∧ ψ.2.x ≠ 0 ∧ ψ.2.y ≠ 0 ∧ ψ.2.z ≠ 0

/-- The joined pairs with every part on a side. -/
def SidedPair : Type := {ψ : Num4 × Num4 // EveryPartOnASide ψ}

/-- The side a part is on: whether it is above nought. -/
def sideOfPart (i : Fin 8) (ψ : SidedPair) : Bool := decide (0 < pairPart i ψ.1)

/-- The turn in place, on the joined pairs with every part on a side. -/
def turnSided (ψ : SidedPair) : SidedPair :=
  ⟨pairTurnInPlace ψ.1, by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ψ.2
    simp only [EveryPartOnASide, pairTurnInPlace, joinPair, qmul, nadd, nscale]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩

/-- The rearrangement of the eight parts under the turn in place: the i-th reads the (7 - i)-th. -/
def turnPerm : Equiv.Perm (Fin 8) :=
  ⟨![7, 6, 5, 4, 3, 2, 1, 0], ![7, 6, 5, 4, 3, 2, 1, 0], by intro i; revert i; decide,
    by intro i; revert i; decide⟩

/-- The parts the turn in place turns over. -/
def turnFlip : Fin 8 → Bool := ![true, true, false, false, true, true, false, false]

/-- The table whose form is the weight: each part scores 1 with itself and 0 with every other. -/
def weightTable : Fin 8 → Fin 8 → ℝ := fun i j => if i = j then 1 else 0

/-- The eight parts of a joined pair, as real numbers. -/
def partsReal (ψ : Num4 × Num4) : Fin 8 → ℝ := fun i => ((pairPart i ψ : ℤ) : ℝ)

end APFPaper6.TurnRule3
