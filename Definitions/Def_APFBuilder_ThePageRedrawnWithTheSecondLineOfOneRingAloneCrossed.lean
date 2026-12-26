/-
name: APFBuilder_ThePageRedrawnWithTheSecondLineOfOneRingAloneCrossed
title: The page redrawn with the second line of one ring alone crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: lone. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ThePageWithRingsAndMoversAndRecordsAllDrawnInMarksAndLinesThatARecordHoldsBack
import Definitions.Def_APFBuilder_TheSecondLineOfARingCrossedAloneAndTheCourseOfThatRing
import Theorems.Thm_APFBuilder_With_the_second_line_of_a_ring_crossed_alone_the_form_never_rests_and_crossed_back_it_settles_some_knocks_on_or_never_rests_as_the_number_of_redrawings_falls

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

variable {n : ℕ}

/-- the page redrawn, with the second line of ring `r₀` alone crossed -/
def lone (r₀ : Fin (n + 1)) : Page n → Page n := redrawPage atRest (only (.inl r₀)) noLine

end APFBuilder.TheBookDrawn
