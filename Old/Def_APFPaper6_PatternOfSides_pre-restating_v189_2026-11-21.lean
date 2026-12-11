/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PatternOfSides
title: The pattern of sides of a joined pair, what the turn in place does to a pattern, and the joined pairs of one weight
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_SidesOfAJoinedPair (pass 83). The author's picture of 2026-11-19 22:15 HST (a weave
 whose crossings are over or under) and his "good,proceed" of 22:20 HST. The rulings of 2026-11-14 and
 2026-11-18 on file, read in the other seat's records.
status: SUPPLIED. That the pattern of sides is what is read at a place, and that a context is a place at
 one weight, are this seat's readings, put in to test the readings on file against the grid world.
statement: patternOf gives the eight sides of a joined pair with no part nought. turnPattern is what the
 turn in place does to a pattern: each side reads the side it trades with, turned over or not.
 readPattern reads one side off a pattern. pairWeight is the weight of a joined pair. pairsOfWeight n is
 the joined pairs of weight n. gridPair lists eight whole numbers, each a count less n, as a joined pair.
-/
import Definitions.Def_APFPaper6_SidesOfAJoinedPair

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The pattern of sides of a joined pair with no part nought. -/
def patternOf (ψ : SidedPair) : Fin 8 → Bool := fun i => sideOfPart i ψ

/-- What the turn in place does to a pattern of sides. -/
def turnPattern (v : Fin 8 → Bool) : Fin 8 → Bool := fun i => xor (turnFlip i) (v (turnPerm i))

/-- Reading one side off a pattern. -/
def readPattern (i : Fin 8) (v : Fin 8 → Bool) : Bool := v i

/-- The weight of a joined pair. -/
def pairWeight (ψ : Num4 × Num4) : ℤ := weight ψ.1 + weight ψ.2

/-- The joined pairs of one weight. -/
def pairsOfWeight (n : ℤ) : Set (Num4 × Num4) := {ψ | pairWeight ψ = n}

/-- Eight counts below m, each read as a whole number less n, as a joined pair. -/
def gridPair (n : ℤ) (m : ℕ) (c : Fin 8 → Fin m) : Num4 × Num4 :=
  ((⟨(c 0 : ℕ) - n, (c 1 : ℕ) - n, (c 2 : ℕ) - n, (c 3 : ℕ) - n⟩ : Num4),
    (⟨(c 4 : ℕ) - n, (c 5 : ℕ) - n, (c 6 : ℕ) - n, (c 7 : ℕ) - n⟩ : Num4))

end APFPaper6.TurnRule3
