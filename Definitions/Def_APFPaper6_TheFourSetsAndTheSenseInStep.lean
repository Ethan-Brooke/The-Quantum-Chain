/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvu, 2026-11-21; not
 gated, not reviewed, not released, not built on the build machine)
name: APFPaper6_TheFourSetsAndTheSenseInStep
title: The four sets of the places of a sub-grid, and the sense in step at a place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: this seat's passes 146 and 147 (the four sets, found by machine; the pattern of pass 77 said by
 sets as + - - +), and the author's ruling of 2026-11-21 06:10 HST, that what is recorded is the way
 round of one hold against another (RULING_what_is_recorded_is_the_way_round_of_one_hold_against_another_
 2026-11-21).
statement: setOfPlace i0 i1 i2 is the set of the place that lies i0, i1, i2 sub-grid steps along the first,
 second and third axes: the pair of the remainders of i0 + i1 and of i0 + i2 on division by two.
 stepSense i1 i2 is the sense in step at such a place: one where i1 + i2 is even, and minus one where it is
 odd. It is the pattern of pass 77 on one sub-grid.
standing: DEFINITIONS ONLY. SUPPLIED. The sub-grid, its three axes, which axis is the first, and the
 pattern are put in. Nothing here is ruled or derived, and nothing is an input.
not_claimed: that the grid world has these sets by anything but the count of pass 146; that a hold has the
 sense in step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Tactic.TypeStar

set_option autoImplicit false
namespace APFPaper6.FourSets

/-- The set of a place of a sub-grid, the place being counted in sub-grid steps along the three axes. -/
def setOfPlace (i0 i1 i2 : ℤ) : ℤ × ℤ := ((i0 + i1) % 2, (i0 + i2) % 2)

/-- The sense in step at a place: the pattern of pass 77 on one sub-grid. -/
def stepSense (i1 i2 : ℤ) : ℤ := if (i1 + i2) % 2 = 0 then 1 else -1

end APFPaper6.FourSets
