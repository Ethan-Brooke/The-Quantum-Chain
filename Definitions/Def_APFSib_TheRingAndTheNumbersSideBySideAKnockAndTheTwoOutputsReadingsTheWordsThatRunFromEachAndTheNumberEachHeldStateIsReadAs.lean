/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_TheRingAndTheNumbersSideBySideAKnockAndTheTwoOutputsReadingsTheWordsThatRunFromEachAndTheNumberEachHeldStateIsReadAs
title: The ring and the numbers side by side: a knock and the two outputs' readings, the words that run from each, and
 the number each held state is read as
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 22:22 Pacific: "proceed", to "Shall I try the B01 move on E4's marks?"
status: SUPPLIED (definitions only).
statement: Letter: a knock, or a reading of one of the two outputs with the value it reads. RunsFrom: a word runs
 from a state when each reading in it reads its value at its turn, the knock moving the state on. The ring at its
 held states: the knock runs held state c to c + 1, and the two outputs read marks 3 and 7 of E4's held state c. A
 number of two whole parts: the knock is multiplication by i, (x, y) to (−y, x), and the two outputs read whether
 each part is above nought. Side: a held state of the ring or a number, one description of both; sideKnock,
 sideP and sideQ act on each as its own; profile is the words that run from it. heldNumber c: the number (1 + i)
 times i^(c + 1).
note: The ring's knock is E4's own: `e4_meets_the_narrower_class` (the record 215 file, E4 the one drawing of the narrower class) gives that crossing
 the input at held state c runs E4 to held state c + 1. Readings that read a value and run only where they read it
 are as the grid world's readings of a record. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRivalAtSixteenConnectionsItsFifthRestTheSignTurnAndRecords201And205ReadAtEveryRest

set_option autoImplicit false

namespace APFSib.RingAsNumber

open APFSib.EightMarks APFSib.FifthRest

/-- A letter: a knock, or a reading of an output with the value it reads. -/
inductive Letter : Type
  | knock : Letter
  | readP (v : Bool) : Letter
  | readQ (v : Bool) : Letter

/-- The words that run from a state of a reader with a knock and two outputs. -/
def RunsFrom {X : Type} (kn : X → X) (p q : X → Bool) : X → List Letter → Prop
  | _, [] => True
  | x, Letter.knock :: w => RunsFrom kn p q (kn x) w
  | x, Letter.readP v :: w => p x = v ∧ RunsFrom kn p q x w
  | x, Letter.readQ v :: w => q x = v ∧ RunsFrom kn p q x w

/-- The ring's knock on its held states. -/
def ringKnock (c : Fin 4) : Fin 4 := c + 1

/-- The ring's first output: mark 3. -/
def ringP (c : Fin 4) : Bool := e4HeldStates c 3

/-- The ring's second output: mark 7. -/
def ringQ (c : Fin 4) : Bool := e4HeldStates c 7

/-- A number's knock: multiplication by i. -/
def numKnock (z : ℤ × ℤ) : ℤ × ℤ := (-z.2, z.1)

/-- A number's first output: whether its first part is above nought. -/
def numP (z : ℤ × ℤ) : Bool := decide (0 < z.1)

/-- A number's second output: whether its second part is above nought. -/
def numQ (z : ℤ × ℤ) : Bool := decide (0 < z.2)

/-- One description of both: a held state of the ring, or a number. -/
abbrev Side : Type := Fin 4 ⊕ (ℤ × ℤ)

def sideKnock : Side → Side
  | .inl c => .inl (ringKnock c)
  | .inr z => .inr (numKnock z)

def sideP : Side → Bool
  | .inl c => ringP c
  | .inr z => numP z

def sideQ : Side → Bool
  | .inl c => ringQ c
  | .inr z => numQ z

/-- The profile: the words that run. -/
def profile (x : Side) (w : List Letter) : Prop := RunsFrom sideKnock sideP sideQ x w

/-- The number each held state is read as: (1 + i) times i^(c + 1). -/
def heldNumber : Fin 4 → ℤ × ℤ := ![(-1, 1), (-1, -1), (1, -1), (1, 1)]

end APFSib.RingAsNumber
