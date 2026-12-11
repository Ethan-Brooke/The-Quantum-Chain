/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_ThePlainRelaySumAndDifferenceAndAQuarterTurnOfAWaysSecondPart
title: The plain relay, which sends a way's two parts to their sum and difference; a quarter turn of a way's
 second part; and the exchange of a way's two parts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 13:56 Pacific: "Also see new work from seeker on
 the origin of the turn and other updates". A direction; not a ruling. The Seeker's origin packet of 7 December
 (MSG 011, RESULT.md, OriginGeometry.lean and OriginControls.lean, his theorems dark and phaseForced). The
 grid's relay is APFPaper6.MarkWorld.relay as typed (Def_APFPaper6_MarkAndMaking): a number's two parts are
 the Gaussian integers a = r + i x and b = y + i z, and the relay sends them to a + i b and a - i b.
status: SUPPLIED definitions, each a typing choice of this seat and none ruled.
statement: definitions only, and no claim.
 1. plainRelay q: the number whose two parts are a + b and a - b, where a and b are q's two parts. The relay
    with no quarter turn in it.
 2. turnSecond q: the number whose parts are a and i b: q with its second part turned a quarter turn.
 3. swapParts q: the number whose parts are b and a: q with its two parts, one on each heading
    (MarkAndMaking.partOn), exchanged.
note: Beside the chain, not under it. Nothing here is a rule of any world on file. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarkAndMaking

set_option autoImplicit false

namespace APFOne.TheTurnInTheRelay

open APFPaper6.TurnRule3

/-- The plain relay: a way's two parts `a` and `b` go to `a + b` and `a - b`. -/
def plainRelay (q : Num4) : Num4 := ⟨q.r + q.y, q.x + q.z, q.r - q.y, q.x - q.z⟩

/-- A quarter turn of a way's second part: `a` and `b` go to `a` and `i b`. -/
def turnSecond (q : Num4) : Num4 := ⟨q.r, q.x, -q.z, q.y⟩

/-- The exchange of a way's two parts: `a` and `b` go to `b` and `a`. -/
def swapParts (q : Num4) : Num4 := ⟨q.y, q.z, q.r, q.x⟩

end APFOne.TheTurnInTheRelay
