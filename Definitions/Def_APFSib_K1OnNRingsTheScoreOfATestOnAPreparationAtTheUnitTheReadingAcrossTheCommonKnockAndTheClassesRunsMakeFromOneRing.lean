/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1OnNRingsTheScoreOfATestOnAPreparationAtTheUnitTheReadingAcrossTheCommonKnockAndTheClassesRunsMakeFromOneRing
title: For K1's end on n rings: the score of a test on a preparation, read at the unit; the reading across the common
 knock; the class a run makes from one ring; and the occupant's score of a completed word
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 06:40 ("do k1"), to Sib's proposal of 06:33: K1's end of record on the
 occupant, on the carrier of K2's readout end (record 165: the carrier is the raw form of the occupant; the
 two-ended scores are readings of the raw form). Built on the master's K2 readout definitions (twoEnded, state,
 rwalkBack) and the runs of ring knocks and ring exchanges (RMove, ract).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. score e p: the score of a test e on a preparation p, both numbers on the n rings: the two-ended score of the
    unit, p in and e out. It is the real part of e-star times p.
 2. commonKnock n: the matrix of the run that knocks every ring once.
 3. acrossKnock e p: the two-ended score of the common knock, p in and e out.
 4. runClass r w: the number the run w makes from ring r's unit number.
 5. wordScore r v w: the occupant's score of a completed word: prepare by the run w from ring r's unit number,
    walk the run v back, and read the state at ring r's unit number.
note: K1's data in Paper 5's form (Def_APFPaper5_K1_OrderedScore) are real spaces of completed preparations and
 tests, an ordered pairing, and a boundary-role exchange. Here both spaces are the numbers on the n rings as a
 real space, the pairing is score, and the exchange is the identity: a number prepared is the number tested for.
 That the pairing is read on the raw form is record 165, not shown here. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFPaper5_K1_OrderedScore

set_option autoImplicit false

namespace APFSib.K1OnNRings

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K2Readout Matrix Complex

variable {n : ℕ}

/-- 1. The score of a test `e` on a preparation `p`: the two-ended score of the unit, `p` in and `e` out. -/
noncomputable def score (e p : Fin n → ℂ) : ℝ := twoEnded p e 1

/-- 2. The common knock: the matrix of the run that knocks every ring once. -/
noncomputable def commonKnock (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ract ((List.finRange n).map RMove.knock)

/-- 3. The reading across the common knock: its two-ended score, `p` in and `e` out. -/
noncomputable def acrossKnock (e p : Fin n → ℂ) : ℝ := twoEnded p e (commonKnock n)

/-- 4. The number the run `w` makes from ring `r`'s unit number. -/
noncomputable def runClass (r : Fin n) (w : List (RMove n)) : Fin n → ℂ := ract w *ᵥ Pi.single r 1

/-- 5. The occupant's score of a completed word: prepare by `w` from ring `r`'s unit number, walk `v` back, and
read the state at ring `r`'s unit number. -/
noncomputable def wordScore (r : Fin n) (v w : List (RMove n)) : ℝ :=
  state (Pi.single r 1) (ract (rwalkBack v) * ract w)

end APFSib.K1OnNRings
