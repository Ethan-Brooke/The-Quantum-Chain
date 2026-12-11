/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPlace_TheNumberAtAPlaceAsTwoWholeGaussianNumbersOneForEachHeadingEachWayReadOnItsOwnHeadingAndTheKnockReadAsTimesIOnEach
title: The number at a place as two whole Gaussian numbers, one for each heading: each unit way read on its own heading
 by its two outputs' signs, and the knock read as times i on each
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 08:33 Pacific: "Let's get started while we wait for the
 sink" (read: the sync), to this seat's question: "Do you want me to bring the two-Gaussian ends into the master tree
 now as new rows and write BASIS 33 at 18 calls?". The candidate tree's D0 (options report, 08:13; side notes 001 and
 002 of both seats), seconded by Sib (side note 002, 08:25). Call 1 (a place's own distinctions are its two outputs);
 call 8 (two modulators are the number at a point); Sib's tallies (Def_APFSib_ATallyOfUnitWays…: UWay, Tally).
status: SUPPLIED definitions, typing choices of this seat: that a unit way's number is the Gaussian number of its two
 outputs' signs, on its own heading; that a tally's number is one such number for each heading, the sum over its
 ways; and the map times i on each heading. The same four whole numbers as Sib's numT, part for part (row 523,
 statement 1), without the turn rule's four-part number, whose product no end uses.
statement: gWay w is the Gaussian number of w's two outputs' signs. numG t is, for each heading, the sum over the
 ways of t on that heading of their numbers counted as often as t holds them. iTimes z multiplies each heading's
 number by i.
note: Three definitions. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace APFPlace.TwoGaussian

open APFSib.UnitWays

/-- A unit way's number on its own heading: the Gaussian number of its two outputs' signs. -/
def gWay (w : UWay) : GaussianInt := ⟨APFMark.Inside.signZ w.2.1, APFMark.Inside.signZ w.2.2⟩

/-- The number of a tally at a place: one whole Gaussian number for each heading. -/
def numG (t : Tally) : GaussianInt × GaussianInt :=
  (∑ w, if w.1 then (t w : GaussianInt) * gWay w else 0, ∑ w, if w.1 then 0 else (t w : GaussianInt) * gWay w)

/-- Times i on each heading. -/
def iTimes (z : GaussianInt × GaussianInt) : GaussianInt × GaussianInt := (⟨0, 1⟩ * z.1, ⟨0, 1⟩ * z.2)

end APFPlace.TwoGaussian
