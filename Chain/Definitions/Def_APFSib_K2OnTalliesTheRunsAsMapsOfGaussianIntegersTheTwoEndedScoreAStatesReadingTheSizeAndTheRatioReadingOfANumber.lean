/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2OnTalliesTheRunsAsMapsOfGaussianIntegersTheTwoEndedScoreAStatesReadingTheSizeAndTheRatioReadingOfANumber
title: For K2 on tallies: the runs as maps of Gaussian integers, the two-ended score, a state's reading, the size and
 the ratio reading of a number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:56 ("yes"), to Sib's question of about 08:48: start the K2 restatement over
 ℚ(i). The builder's MSG 330 (08:52), item 1: K2's ends restated on S's raw form over ℚ(i), the step before record
 165 can be walked out, under R 181 (the occupant's reading of the whole is under the calculus: numbers are read up
 to a common scale). Built on the master's runs of ring knocks and ring exchanges (RMove).
status: SUPPLIED definitions. Nothing here is an input. None of them uses the master's twoEnded, state or scores.
statement: in words. A number on the n rings is a Gaussian integer for each ring: a tally's number, S's raw form over
 the Gaussian integers.
 1. rmatZ m: a move's map of Gaussian integers: a ring knock multiplies its ring by i; an exchange moves the rings.
 2. ractZ w: a run's map, its moves' maps composed.
 3. scoreZ x y X: the two-ended score of a map X of Gaussian integers, x in and y out: a whole number.
 4. readZ x E: the state at x reading E: its score with x at both ends.
 5. sizeZ x: the state at x reading the unit: the number's size.
 6. readQ x E: the ratio reading: readZ over sizeZ, a rational number.
note: Under R 181 what is read of a number is read up to a common scale, so the reading of record is the ratio
 reading; readZ is its numerator. Whether these definitions are grounded by call 8, hsigma and R 181, or carry
 record 165's content, is the count walk's question. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_RunsOfRingKnocksAndRingExchangesOnNRingsTheirMatrixAndOneRingPerColumn
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace APFSib.K2OnTallies

open APFOccupant.RingWordsSpread Matrix

variable {n : ℕ}

/-- 1. A move's map of Gaussian integers. -/
def rmatZ : RMove n → Matrix (Fin n) (Fin n) GaussianInt
  | .knock k => diagonal (Function.update 1 k ⟨0, 1⟩)
  | .exch σ => of fun a b => if b = σ a then 1 else 0

/-- 2. A run's map. -/
def ractZ : List (RMove n) → Matrix (Fin n) (Fin n) GaussianInt
  | [] => 1
  | m :: w => rmatZ m * ractZ w

/-- 3. The two-ended score of a map, `x` in and `y` out. -/
def scoreZ (x y : Fin n → GaussianInt) (X : Matrix (Fin n) (Fin n) GaussianInt) : ℤ :=
  (star y ⬝ᵥ (X *ᵥ x)).re

/-- 4. The state at `x` reading `E`. -/
def readZ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) : ℤ := scoreZ x x E

/-- 5. A number's size. -/
def sizeZ (x : Fin n → GaussianInt) : ℤ := readZ x 1

/-- 6. The ratio reading. -/
def readQ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) : ℚ := (readZ x E : ℚ) / (sizeZ x : ℚ)

end APFSib.K2OnTallies
