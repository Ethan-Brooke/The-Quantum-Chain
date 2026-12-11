/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_AQuarterTurnOfOneRowOfTheJointField
title: A quarter turn of one row of the joint field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_076 (2026-12-08 18:37 Pacific),
 package seeker_076_fifth_tick_and_row_phase.zip (sha256
 43b3962bdfc5f77eb1def327a37b0ea62366aa5bcb145fd65be79c549c36bbaf), this file's code sha256
 f33e477919c4c5b283e75697b01bd280fe83f49786215f17b172b7799f5c0cd0; matched at Sib's seat (Sib 273, section 1). The
 Seeker asks this seat to take the clean candidates into the assembly with row numbers. The author to this seat,
 2026-12-08 19:16 Pacific: "proceed". Row 513.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Definitions only.
statement: definitions only. rowTurn g F turns the first row of the joint field F by the phase g at each place,
 keeping the second row whole.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheRelativeProductOfTwoOpposedSlotsAndTheNextSixCyclicTicks

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.OpposedHome APFOne.SixTicksHome APFOne.TheHandOfAPlace

namespace APFOne.SecondWayRowTurn

/-- Change the phase of the first row, keeping the full second row.
    The phase may depend on the first way's (stationary) position. -/
def rowTurn (g : V3 → ZMod 4) (F : JField) : JField :=
  fun p q => (iPow (g p) (F p q).1, (F p q).2)
end APFOne.SecondWayRowTurn
