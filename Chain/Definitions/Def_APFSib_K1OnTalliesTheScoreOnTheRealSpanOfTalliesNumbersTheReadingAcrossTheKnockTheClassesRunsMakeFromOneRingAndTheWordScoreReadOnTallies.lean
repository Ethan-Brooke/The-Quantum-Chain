/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1OnTalliesTheScoreOnTheRealSpanOfTalliesNumbersTheReadingAcrossTheKnockTheClassesRunsMakeFromOneRingAndTheWordScoreReadOnTallies
title: For K1's end on tallies: the score on the real span of tallies' numbers, the reading across the knock, the
 classes runs make from one ring, and the occupant's score of a completed word read on tallies
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: MSG builder 341 (12:12), on the author's word of 12:10: "the_K1_end_on_tallies", K1's three hypotheses and
 Linearizes read on tallies' numbers through scoreZ, with no twoEnded or state; the last step to 11 (R 184). The
 author to Sib, 12:13: "you have work from builder". K1's hypotheses are Paper 5's, as the master types them
 (Def_APFPaper5_K1_OrderedScore). Used: this packet's tallies definitions (scoreZ, readZ, ractZ) and the master's
 rwalkBack.
status: SUPPLIED definitions. Nothing here is an input. None uses the master's twoEnded, state or scores.
statement: in words.
 1. scoreT: the score of a test on a preparation on the real span of the numbers on n rings, the real part of the
    test's mirror times the preparation, ring by ring. Paper 5's K1 asks for a real space; this is the real span of
    tallies' numbers.
 2. acrossKnockT: the reading across the common knock, the score with the preparation times i.
 3. classZ: the class a run makes from ring r's unit number, in Gaussian integers.
 4. classT: the same class in the real span.
 5. wordScoreZ: the occupant's score of a completed word read on tallies: prepare by one run from ring r's unit
    number, walk another back, and read at ring r's unit number with the restated reading readZ.
note: These mirror the definitions of K1's end on n rings (row 905), with the master's twoEnded and state replaced by
 scoreZ and readZ on Gaussian-integer numbers.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2OnTalliesTheRunsAsMapsOfGaussianIntegersTheTwoEndedScoreAStatesReadingTheSizeAndTheRatioReadingOfANumber
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFPaper5_K1_OrderedScore

set_option autoImplicit false

namespace APFSib.K1OnTallies

open APFOccupant.RingWordsSpread APFSib.K2Readout APFSib.K2OnTallies Matrix Complex

variable {n : ℕ}

/-- 1. The score of a test on a preparation, on the real span of the numbers on n rings: the real part of the test's
mirror times the preparation, ring by ring. On Gaussian-integer numbers it is K2's restated score at the unit. -/
noncomputable def scoreT (e p : Fin n → ℂ) : ℝ := ∑ i, (star (e i) * p i).re

/-- 2. The reading across the common knock on the same span: the score with the preparation knocked. -/
noncomputable def acrossKnockT (e p : Fin n → ℂ) : ℝ := scoreT e (fun i => I * p i)

/-- 3. The class a run makes from ring r's unit number, in Gaussian integers. -/
def classZ (r : Fin n) (w : List (RMove n)) : Fin n → GaussianInt := ractZ w *ᵥ Pi.single r 1

/-- 4. The same class in the real span. -/
noncomputable def classT (r : Fin n) (w : List (RMove n)) : Fin n → ℂ :=
  fun i => GaussianInt.toComplex (classZ r w i)

/-- 5. The occupant's score of a completed word, read on tallies: prepare by w from ring r's unit number, walk v
back, and read at ring r's unit number with the restated reading. -/
def wordScoreZ (r : Fin n) (v w : List (RMove n)) : ℤ := readZ (Pi.single r 1) (ractZ (rwalkBack v) * ractZ w)

end APFSib.K1OnTallies
