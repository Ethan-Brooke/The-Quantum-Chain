/-
name: APFSEO_FourPreparationsAndTheirComparisons
title: Four preparations and their comparisons
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Probe, coords, OnProbes. Two alike, two opposed, and each after the common knock.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoMovesOfTwoRingsOnTheirFourRealNumbers
import Theorems.Thm_APFSEO_A_table_of_records_on_two_rings_is_kept_by_the_second_rings_turn_and_by_the_crossing_exactly_when_it_is_one_number_on_the_diagonal_and_nought_off_it

set_option autoImplicit false

namespace TwoRingStudy

open APFPaper5.K1 APFSib.K1OnRecords APFSib.MobiusOccupant.ContextHoldReach

def Probe (o : Raw) : Prop :=
  o = same ∨ o = opposite ∨ o = cknock same ∨ o = cknock opposite

noncomputable def coords (o : Raw) : Coeff := outCoord (phases o)

def OnProbes (G : Table) (F : Raw → Raw) : Prop :=
  ∀ o p, Probe o → Probe p →
    tableForm G (coords (F o)) (coords (F p)) = tableForm G (coords o) (coords p)

end TwoRingStudy
