/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_ATallyOfUnitWaysOnAJointEachACornerAndTheModulatorsTwoOutputsItsNumberATableOnPairsSummedOverTwoTalliesAndTheProductOfTwoUnitWays
title: A tally of unit ways on a joint, each a corner and the modulator's two outputs; its number; a table on
 pairs summed over two tallies; and the product of two unit ways
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 18:30 Pacific: "Proceed", on this seat's line before it: "then type the tally on
 a joint so the share of rows 267 and 268 rests on the four readings". Row 270's definitions
 (APFSib.UnitWays). The joint of two ways (APFPaper6.TwoWays.Joint2).
status: SUPPLIED definitions. That a joint holds a tally of unit ways, each at one corner, and that a score of
 two tallies is summed over pairs of ways, are the reading under test. Neither is derived.
statement: in words.
 1. (JWay) A unit way on a joint: a row, the first or the second, and a unit way of row 270. The row and the
    unit way's heading are its corner; the two outputs are its reading.
 2. (JTally, rowOf) A tally on a joint: a whole number for each unit way. And its part on one row, a tally of
    row 270.
 3. (numJ) The number of a tally on a joint: on each row, the number of its part there.
 4. (overlapJ, scoreJ) The overlap of two unit ways on a joint: nought on different rows, row 270's overlap on
    one row. And the score of two tallies, the overlap summed over pairs.
 5. (knockJ) A tally on a joint with every way knocked.
 6. (pairJ) Any table on pairs of unit ways on a joint, summed over the pairs of two tallies.
 7. (evenTally) For eight whole numbers, a tally whose number has twice those numbers as its parts.
 8. (areaU, prodNum) For two unit ways on one heading, the first's first output with the second's second, less
    the first's second with the second's first. And the product of the numbers of two unit ways, one of each
    way of a joint, as two whole parts.
note: Nothing here says a score, a tally or a share is a probability. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays

namespace APFSib.JointWays

/-- 1. A unit way on a joint: a row (true for the first) and a unit way. -/
abbrev JWay : Type := Bool × UWay

/-- 2. A tally of unit ways on a joint. -/
abbrev JTally : Type := JWay → ℤ

/-- 2. The part of a tally on one row. -/
def rowOf (b : Bool) (n : JTally) : Tally := fun w => n (b, w)

/-- 3. The number of a tally on a joint. -/
def numJ (n : JTally) : APFPaper6.TwoWays.Joint2 := (numT (rowOf true n), numT (rowOf false n))

/-- 4. The overlap of two unit ways on a joint. -/
def overlapJ (v v' : JWay) : ℤ := if v.1 = v'.1 then overlapU v.2 v'.2 else 0

/-- 4. The score of two tallies on a joint, summed over pairs of ways. -/
def scoreJ (n n' : JTally) : ℤ := ∑ v, ∑ v', n v * overlapJ v v' * n' v'

/-- 5. A tally on a joint with every way knocked. -/
def knockJ (n : JTally) : JTally := fun v => knockT (rowOf v.1 n) v.2

/-- 6. A table on pairs of unit ways on a joint, summed over the pairs of two tallies. -/
def pairJ (g : JWay → JWay → ℝ) (n n' : JTally) : ℝ := ∑ v, ∑ v', (n v : ℝ) * g v v' * (n' v' : ℝ)

/-- 7. A tally whose number has twice the eight given numbers as its parts. -/
def evenTally (u : Fin 8 → ℤ) : JTally := fun v =>
  if v = (true, true, false, false) then u 0 + u 1
  else if v = (true, true, false, true) then u 0 - u 1
  else if v = (true, false, false, false) then u 2 + u 3
  else if v = (true, false, false, true) then u 2 - u 3
  else if v = (false, true, false, false) then u 4 + u 5
  else if v = (false, true, false, true) then u 4 - u 5
  else if v = (false, false, false, false) then u 6 + u 7
  else if v = (false, false, false, true) then u 6 - u 7
  else 0

/-- 8. Of two unit ways on one heading: the first's first output with the second's second, less the first's
second with the second's first. -/
def areaU (w w' : UWay) : ℤ :=
  if w.1 = w'.1 then signZ w.2.1 * signZ w'.2.2 - signZ w.2.2 * signZ w'.2.1 else 0

/-- 8. The product of the numbers of two unit ways, as two whole parts. -/
def prodNum (w1 w2 : UWay) : ℤ × ℤ :=
  (signZ w1.2.1 * signZ w2.2.1 - signZ w1.2.2 * signZ w2.2.2,
    signZ w1.2.1 * signZ w2.2.2 + signZ w1.2.2 * signZ w2.2.1)

end APFSib.JointWays
