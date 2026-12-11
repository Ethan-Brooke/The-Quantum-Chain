/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
title: A tally of unit ways at a place, each the modulator's two outputs on a heading; its number; the overlap
 of two ways; and the score of two tallies summed over pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 17:20 Pacific, of the carrying of a score to numbers: "this comes from spencer
 brown - is the connection formalized?"; and 17:37: "Check the physics on your one question then let's
 proceed", the question being what in the calculus a sum of two readings is. The builder's reading of two
 modulators as the number of a place (APFMark.Inside: signZ, numOfOne, numOfTwo; his file of 2026-11-26). The way's number
 (APFPaper6.TurnRule3.Num4).
status: SUPPLIED definitions. That a place holds a tally of ways, and that a score of two tallies is summed
 over pairs of ways, are chosen here as the reading to be tested. Neither is derived, and neither is in the
 calculus of the mark as typed, where two marks beside each other are one.
statement: in words.
 1. (UWay) A unit way at a place: a heading, the first or the second, and the modulator's two outputs.
 2. (numU) Its number: on the first heading the two outputs read as signs fill the first two parts, on the
    second the last two. It is numOfOne's reading, and numOfTwo's on each heading.
 3. (Tally) A tally: for each unit way a whole number, how many of it the place holds. A tally with a
    part below nought is a formal difference of two tallies.
 4. (numT) The number of a tally: the unit ways' numbers added part by part, each as often as it is tallied.
 5. (overlapU) The overlap of two unit ways: nought on different headings; on one heading, the product of
    their signs on the first output plus the product on the second. It is the outputs they read alike less
    the outputs they read unlike.
 6. (agreeU) Their agreement: nought on different headings; on one heading, the number of outputs they read
    alike.
 7. (scoreT, agreeT) The score of two tallies: the overlap summed over every pair of a way of the one and a
    way of the other. And the same sum with the agreement in the overlap's place.
 8. (countOn) How many ways a tally holds on a heading.
 9. (oppU, knockU, knockT, single) A unit way crossed on both outputs; a unit way knocked, its two outputs
    turned a quarter; a tally with every way knocked; and the tally of one unit way.
 10. (pairT) Any table on pairs of unit ways, summed over the pairs of two tallies.
note: The physics the reading is taken from: where two ways reach one place and no record says which, what is
 held is both, and a score of what is held is taken over pairs of ways. A count of knocks is not such a sum:
 knocks compose as turns. Nothing here says a score, a tally or a share is a probability. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open APFPaper6.TurnRule3 APFMark.Inside

namespace APFSib.UnitWays

/-- 1. A unit way at a place: a heading (true for the first) and the modulator's two outputs. -/
abbrev UWay : Type := Bool × Bool × Bool

/-- 2. The number of a unit way. -/
def numU (w : UWay) : Num4 :=
  if w.1 then ⟨signZ w.2.1, signZ w.2.2, 0, 0⟩ else ⟨0, 0, signZ w.2.1, signZ w.2.2⟩

/-- 3. A tally of unit ways at a place. -/
abbrev Tally : Type := UWay → ℤ

/-- 4. The number of a tally. -/
def numT (n : Tally) : Num4 :=
  ⟨∑ w, n w * (numU w).r, ∑ w, n w * (numU w).x, ∑ w, n w * (numU w).y, ∑ w, n w * (numU w).z⟩

/-- 5. The overlap of two unit ways. -/
def overlapU (w w' : UWay) : ℤ :=
  if w.1 = w'.1 then signZ w.2.1 * signZ w'.2.1 + signZ w.2.2 * signZ w'.2.2 else 0

/-- 6. The agreement of two unit ways. -/
def agreeU (w w' : UWay) : ℤ :=
  if w.1 = w'.1 then (if w.2.1 = w'.2.1 then 1 else 0) + (if w.2.2 = w'.2.2 then 1 else 0) else 0

/-- 7. The score of two tallies, summed over pairs of ways. -/
def scoreT (n n' : Tally) : ℤ := ∑ w, ∑ w', n w * overlapU w w' * n' w'

/-- 7. The agreement of two tallies, summed over pairs of ways. -/
def agreeT (n n' : Tally) : ℤ := ∑ w, ∑ w', n w * agreeU w w' * n' w'

/-- 8. How many ways a tally holds on a heading. -/
def countOn (h : Bool) (n : Tally) : ℤ := ∑ w : UWay, if w.1 = h then n w else 0

/-- 9. A unit way crossed on both outputs. -/
def oppU (w : UWay) : UWay := (w.1, !w.2.1, !w.2.2)

/-- 9. A unit way knocked: its two outputs turned a quarter. -/
def knockU (w : UWay) : UWay := (w.1, !w.2.2, w.2.1)

/-- 9. A tally with every way knocked. -/
def knockT (n : Tally) : Tally := fun w => n (w.1, w.2.2, !w.2.1)

/-- 9. The tally of one unit way. -/
def single (w : UWay) : Tally := fun v => if v = w then 1 else 0

/-- 10. A table on pairs of unit ways, summed over the pairs of two tallies. -/
def pairT (g : UWay → UWay → ℝ) (n n' : Tally) : ℝ := ∑ w, ∑ w', (n w : ℝ) * g w w' * (n' w' : ℝ)

end APFSib.UnitWays
