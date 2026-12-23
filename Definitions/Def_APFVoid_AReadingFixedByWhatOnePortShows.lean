/-
name: APFVoid_AReadingFixedByWhatOnePortShows
title: A reading fixed by what one port shows
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 uses: equal arrays at the port give equal readings, on the sixteen settings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSumAndTheDifferenceOfTheTwoTurnedArraysAndANumberReadFromThem
import Theorems.Thm_APFVoid_the_sum_and_the_difference_of_the_two_turned_arrays_arrive_together_at_two_ports_and_the_product_is_read_off_the_sum_alone
import Theorems.Thm_APFVoid_a_reading_that_adds_hears_only_the_sum_of_the_two_turned_arrays_exactly_when_it_has_one_shared_turn_and_two_values_then_make_it_the_product

set_option autoImplicit false

namespace Astra.PortSelection316

open APFSib.JointSheets APFSib.TwoSums

open Astra.CommonRead316 Astra.DutyTrace316 Astra.ReceivedPorts316

/-- On the sixteen reached inputs, the value is computable from one port
    precisely when equal arrays at that port give equal values. -/
def uses (port : JointM → JointM) (R : JointM →+ GaussianInt) :=
  ∀ a b : Setting, port (array a) = port (array b) → R (array a) = R (array b)

end Astra.PortSelection316
