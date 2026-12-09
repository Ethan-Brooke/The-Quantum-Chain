/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFOne_AFamilyOfContextsOfTwoModulatorsAtAPointTheWaysEachHoldsTheTallyTheyHoldAndTheirCountsOneAndTwoWaysAtATime
title: A family of contexts of two modulators at a point: the ways each holds, the tally they hold, and their
 counts one and two ways at a time
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:23 Pacific: "Proceed", to this seat's offer of
 17:21 to try deriving piece 1a, that the family of contexts at a point holds a tally of the ways that reach
 it. A direction; not a ruling. Record 107: a place is the family of contexts at a point. 19 November 09:43
 HST: what is counted where ways meet is the ways one and two at a time. Sib's tallies of 1 December and her
 theorem that two modulators read as the number of the tally of one way on each heading. Row 372.
status: SUPPLIED definitions, each a typing choice of this seat and none ruled: that a family of contexts at
 a point is a finite list of contexts of two modulators; that the ways one context holds are the way its first
 modulator reads on the first heading and the way its second reads on the second; that the tally a family
 holds is those ways counted over its members; and that a count of the family one way at a time against a
 tally, and two ways at a time, is summed over its members and over pairs of its members, by a table on pairs
 of unit ways, as 09:43 has it.
statement: definitions only, and no claim.
contents: waysOf, Family, tallyOf, countOne, countTwo, FamilyField.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Definitions.Def_APFOne_AFieldOfMarksAContextOfTwoModulatorsAtEveryPointOfTheGridAndWhatItReadsThere

set_option autoImplicit false

namespace APFOne.FamilyAtAPoint

open APFMark.Inside (St modulator readsCell)
open APFSib.UnitWays (UWay Tally single)

/-- The ways one context of two modulators holds: the first modulator's way on the first heading and the
second's on the second, each counted once. -/
def waysOf (c : St modulator × St modulator) : Tally :=
  fun v => single (true, (readsCell c.1).2 3, (readsCell c.1).2 7) v +
    single (false, (readsCell c.2).2 3, (readsCell c.2).2 7) v

/-- A family of contexts at a point: finitely many contexts of two modulators. -/
abbrev Family : Type := List (St modulator × St modulator)

/-- The tally a family holds: the ways of its members, counted. -/
def tallyOf (fam : Family) : Tally := (fam.map waysOf).sum

/-- A count of a family one way at a time against a tally, by a table on pairs of unit ways, summed over its
members. -/
def countOne (P : UWay → UWay → ℤ) (m : Tally) (fam : Family) : ℤ :=
  (fam.map fun c => ∑ v, ∑ v', waysOf c v * P v v' * m v').sum

/-- A count of a family two ways at a time, by a table on pairs of unit ways, summed over every pair of its
members. -/
def countTwo (P : UWay → UWay → ℤ) (fam : Family) : ℤ :=
  (fam.map fun c => (fam.map fun c' => ∑ v, ∑ v', waysOf c v * P v v' * waysOf c' v').sum).sum

/-- A field of families: a family of contexts at every point of the grid. -/
abbrev FamilyField : Type := APFPaper6.TurnRule3.V3 → Family

end APFOne.FamilyAtAPoint
