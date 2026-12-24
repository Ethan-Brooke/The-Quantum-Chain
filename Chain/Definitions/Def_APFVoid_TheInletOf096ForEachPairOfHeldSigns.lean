/-
name: APFVoid_TheInletOf096ForEachPairOfHeldSigns
title: The inlet of 096 for each pair of held signs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 inlet: the field at the inlet. signal, readPort: two readings of it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FivePreparationsOfTwoSignsOrNoneOn096AndTheWholeWordOfEach
import Theorems.Thm_APFVoid_two_held_signs_of_096_reach_the_original_merge_as_their_sum_with_no_record_of_either_and_an_opposite_pair_has_every_paid_future_of_no_pair

set_option autoImplicit false

noncomputable section

namespace Astra.HeldInletComparison

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open TwoWaysGrid (JField onlyAtJ)

open TicksBeforePair (site)

open WriterBoundary (addField)

open HeldPortGate (count sign)

open HeldPortFlight (launch finish position)

open HeldIntoMerge (Offer ready sum route)

def inlet (a b : Bool) : JField := (launch (count a b)).1.2

-- A fixed way of evaluating the delivered inlet. It has no separate record claim.

def signal (F : JField) : ℤ := ((F site (position 0)).1.x +
    (F site (position 1)).1.x) + (F site (position 2)).1.x

def readPort (F : JField) : ℤ := (F site (position 0)).2.r

end Astra.HeldInletComparison
