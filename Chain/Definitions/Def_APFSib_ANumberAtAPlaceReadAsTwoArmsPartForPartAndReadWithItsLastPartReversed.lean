/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_ANumberAtAPlaceReadAsTwoArmsPartForPartAndReadWithItsLastPartReversed
title: Two readings of a number at a place (the builder's `Num4`, of Paper 6) as what two arms hold (this seat's
 `Held` of the chain joined, of this morning). Each arm holds a two-part number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: SUPPLIED definitions, chosen by this seat. Nothing is asserted and nothing is derived from the inputs.
statement: in words. `armsPlain`: part for part. The first arm holds the plain and first parts, the second arm
 the second and third parts. This is the reading the builder's `jointOf` and `heldOf` use for a joint of two
 ways. `armsReversed`: the same with the last part reversed. This is the reading the builder's `heldOfNum` uses
 for a turn in place. Nothing is asserted here. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged. Defined: armsPlain: A number at a place read as what two arms hold, part for part. armsReversed: A
 number at a place read as what two arms hold, with its last part reversed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoArmsEachHoldingATwoPartNumberTheCommonKnockTheCountsAfterAProcessAsEffectsAndTheirReadings
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false

namespace APFSib.NumberAsArms

open APFSib.ChainJoined APFPaper6.TurnRule3

/-- A number at a place read as what two arms hold, part for part. -/
def armsPlain (q : Num4) : Held := ![(q.r : ℝ), (q.x : ℝ), (q.y : ℝ), (q.z : ℝ)]

/-- A number at a place read as what two arms hold, with its last part reversed. -/
def armsReversed (q : Num4) : Held := ![(q.r : ℝ), (q.x : ℝ), (q.y : ℝ), -(q.z : ℝ)]

end APFSib.NumberAsArms
