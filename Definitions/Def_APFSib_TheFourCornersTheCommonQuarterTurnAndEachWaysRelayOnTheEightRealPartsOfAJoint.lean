/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_TheFourCornersTheCommonQuarterTurnAndEachWaysRelayOnTheEightRealPartsOfAJoint
title: The four corners, the common quarter turn and each way's relay, on the eight real parts of a joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-02 09:23 Pacific: "proceed", on this seat's line before it: "Next I type the first
 item on the order of work: that the three behaviours, asked on the span, give the law there". The world's own
 operations on a joint of whole numbers, which these follow part by part: the part on a heading
 (APFPaper6.MarkWorld.partOn), the common quarter turn (APFPaper6.TwoWays.jquarter), the relay of a way's number
 (APFPaper6.MarkWorld.relay) and the exchange of the two ways (APFPaper6.TwoWaysGrid.swapJ). The order of the
 eight parts is that of APFSib.Score.coords8.
status: SUPPLIED definitions. They are the whole-number operations written with real parts in the same places.
 That they agree with the world's operations on whole joints is proved in the theorem file that uses them.
statement: in words. The eight real parts are a joint's two numbers, four parts each, in the order of coords8.
 1. (corner0 to corner3) The part at one corner: two of the eight parts kept, the other six nought.
 2. (quarterR) The common quarter turn: in each corner the pair (a, b) goes to (-b, a).
 3. (relaySecondR) The second way's relay: each of the two numbers (r, x, y, z) goes to
    (r - z, x + y, r + z, x - y).
 4. (relayFirstR) The first way's relay: the same after the two ways are exchanged, and exchanged back.
note: Nothing here says a real joint is held by the world. The world's joints have whole parts. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt

set_option autoImplicit false

namespace APFSib.SpanOps

/-- 1. The part at the first corner. -/
def corner0 (v : Fin 8 → ℝ) : Fin 8 → ℝ := ![v 0, v 1, 0, 0, 0, 0, 0, 0]

/-- 1. The part at the second corner. -/
def corner1 (v : Fin 8 → ℝ) : Fin 8 → ℝ := ![0, 0, v 2, v 3, 0, 0, 0, 0]

/-- 1. The part at the third corner. -/
def corner2 (v : Fin 8 → ℝ) : Fin 8 → ℝ := ![0, 0, 0, 0, v 4, v 5, 0, 0]

/-- 1. The part at the fourth corner. -/
def corner3 (v : Fin 8 → ℝ) : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, v 6, v 7]

/-- 2. The common quarter turn on the eight real parts. -/
def quarterR (v : Fin 8 → ℝ) : Fin 8 → ℝ := ![-v 1, v 0, -v 3, v 2, -v 5, v 4, -v 7, v 6]

/-- 3. The second way's relay on the eight real parts. -/
def relaySecondR (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![v 0 - v 3, v 1 + v 2, v 0 + v 3, v 1 - v 2, v 4 - v 7, v 5 + v 6, v 4 + v 7, v 5 - v 6]

/-- 4. The first way's relay on the eight real parts. -/
def relayFirstR (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![v 0 - v 5, v 1 + v 4, v 2 - v 7, v 3 + v 6, v 0 + v 5, v 1 - v 4, v 2 + v 7, v 3 - v 6]

end APFSib.SpanOps
