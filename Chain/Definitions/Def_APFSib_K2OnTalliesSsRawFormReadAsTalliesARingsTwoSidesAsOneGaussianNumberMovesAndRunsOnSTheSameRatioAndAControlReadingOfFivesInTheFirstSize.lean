/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2OnTalliesSsRawFormReadAsTalliesARingsTwoSidesAsOneGaussianNumberMovesAndRunsOnSTheSameRatioAndAControlReadingOfFivesInTheFirstSize
title: For K2 on tallies: S's raw form read as tallies (a ring's two sides as one Gaussian number), moves and runs on
 S, two numbers of the same ratio, and a control reading of the fives in the first ring's size
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 10:14 ("finish your todo list"), Sib's items M3 and M4 of the team's to-do
 list (TODO by Sib, 09:55): put the tallies restatement on S (MSG builder 330, item 1), and MSG builder 330 §3's
 gap, that every reading of two rings is a function of their ratio. S is the builder's pass 605 definitions
 (round, roundBack, bothWays), carried in this packet byte for byte (a71232e7…), unlanded.
status: SUPPLIED definitions. Nothing here is an input. None uses the master's twoEnded, state or scores.
statement: in words.
 1. gaussOf: a ring's two sides (a, b) read as the Gaussian number a + b i, as pass 605's statement 5 reads them.
 2. gaussN: S's raw form on n rings read as tallies' numbers, ring by ring.
 3. sMove: a ring's knock is one round of S on that ring's two sides; an exchange moves the rings.
 4. sRun: a run on S's raw form, its moves done in order, the last first, as ractZ composes.
 5. readS: a state's reading on S's raw form, the reading at its tallies' number.
 6. SameRatio: two numbers on two rings have the same ratio, cross-multiplied.
 7. fivesInTheFirstSize: whether five divides the first ring's size an odd number of times. A control only.
note: The reading of a ring's two sides as one number (1) is the identification pass 605 already makes. Whether it,
 with these definitions, carries record 165's content is the count walk's and the author's question.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OnTalliesTheRunsAsMapsOfGaussianIntegersTheTwoEndedScoreAStatesReadingTheSizeAndTheRatioReadingOfANumber
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace APFSib.K2OnTallies

open APFOccupant.RingWordsSpread APFOccupant.StripForm Matrix

variable {n : ℕ}

/-- 1. A ring's two sides read as one Gaussian number: the first side its first part, the second its second. -/
def gaussOf (x : ℤ × ℤ) : GaussianInt := ⟨x.1, x.2⟩

/-- 2. S's raw form on n rings, read as tallies' numbers: each ring's two sides as one Gaussian number. -/
def gaussN (x : Fin n → ℤ × ℤ) : Fin n → GaussianInt := fun k => gaussOf (x k)

/-- 3. A move on S's raw form: a ring's knock is one round on that ring's two sides; an exchange moves the rings. -/
def sMove : RMove n → (Fin n → ℤ × ℤ) → (Fin n → ℤ × ℤ)
  | .knock k, x => Function.update x k (APFOccupant.StripForm.round (x k))
  | .exch σ, x => fun a => x (σ a)

/-- 4. A run on S's raw form: its moves done in order, the last first. -/
def sRun : List (RMove n) → (Fin n → ℤ × ℤ) → (Fin n → ℤ × ℤ)
  | [], x => x
  | m :: w, x => sMove m (sRun w x)

/-- 5. A state's reading on S's raw form: the reading at its tallies' number. -/
def readS (x : Fin n → ℤ × ℤ) (E : Matrix (Fin n) (Fin n) GaussianInt) : ℤ := readZ (gaussN x) E

/-- 6. Two numbers on two rings have the same ratio: cross-multiplied, they agree. -/
def SameRatio (x y : Fin 2 → GaussianInt) : Prop := x 0 * y 1 = y 0 * x 1

/-- 7. A reading of two rings for the control: whether five divides the first ring's size an odd number of times. -/
def fivesInTheFirstSize (x : Fin 2 → GaussianInt) : ℕ := (x 0).norm.natAbs.factorization 5 % 2

end APFSib.K2OnTallies
