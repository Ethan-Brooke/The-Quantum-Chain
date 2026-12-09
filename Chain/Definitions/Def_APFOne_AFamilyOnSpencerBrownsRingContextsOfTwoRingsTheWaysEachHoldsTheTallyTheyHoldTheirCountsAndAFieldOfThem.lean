/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem
title: A family on Spencer-Brown's ring: contexts of two rings, the ways each holds, the tally they hold, their
 counts, and a field of them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 12:08 Pacific: "The first coordinate and proceed"
 (record 117): the family is to be rebuilt on Spencer-Brown's ring directly, taking the world of marks with
 wires off the chain. Record 107: a place is the family of contexts at a point. Call 8 (record 109): two
 modulators are the number at a point. 19 November 09:43 HST: what is counted where ways meet is the ways one
 and two at a time. K1's ring as typed (Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee: a side
 and a ring of eight marks, driven by Spencer-Brown's eightStep). Sib's tallies of 1 December. The shapes are
 those of row 374 (Def_APFOne_AFamilyOfContextsOfTwoModulatorsAtAPoint...), which stays on file.
status: SUPPLIED definitions, each a typing choice of this seat and none ruled: that a context of two
 modulators is two of K1's rings, each a side and eight marks; that the ways one context holds are the way its
 first ring's outputs, marks 3 and 7, read on the first heading and the way its second's read on the second;
 that a family of contexts at a point is a finite list of them; that the tally a family holds is those ways
 counted over its members; that a count one and two ways at a time is summed over its members and over pairs
 of its members, by a table on pairs of unit ways; and that a field of them is one family at every point.
statement: definitions only, and no claim.
contents: Ctx2, waysOf, Family, tallyOf, countOne, countTwo, FamilyField.
note: Beside row 374, not in place of it. The same shapes, with each modulator read on K1's ring and not
 through the world of marks with wires. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false

namespace APFOne.FamilyOnTheRing

open APFSib.UnitWays (UWay Tally single)

/-- A context of two modulators on Spencer-Brown's ring: each a side and a ring of eight marks. -/
abbrev Ctx2 : Type := APFPaper5.K1.SideAndRing.St × APFPaper5.K1.SideAndRing.St

/-- The ways one context holds: the first ring's outputs, marks 3 and 7, on the first heading, and the second's
on the second, each counted once. -/
def waysOf (c : Ctx2) : Tally :=
  fun v => single (true, c.1.2 3, c.1.2 7) v + single (false, c.2.2 3, c.2.2 7) v

/-- A family of contexts at a point: finitely many contexts of two rings. -/
abbrev Family : Type := List Ctx2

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

end APFOne.FamilyOnTheRing
