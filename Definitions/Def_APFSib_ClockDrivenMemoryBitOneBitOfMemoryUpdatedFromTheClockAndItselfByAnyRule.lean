/-
APF Foundation Ledger — definition node (Sib, counting pass 6, 2026-12-11; not gated, not reviewed)
name: APFSib_ClockDrivenMemoryBitOneBitOfMemoryUpdatedFromTheClockAndItselfByAnyRule
title: Clock-driven memory bit: one bit of memory updated from the clock and itself by any rule
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 ("All right, let's find out"): why the occupant counts by halves.
status: DEFINITION.
statement: driven G x0 m0 t is the pair (clock, memory) at step t, from the start (x0, m0), where the clock crosses
 each step and the memory's next value is G of the clock and the memory now.
note: One bit is the least memory a held value can have beyond its clock reading. G ranges over all sixteen rules.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CountingByHalvesTheClockOfTheCrossingFedBackACounterByHalvesTheQuarterTurnOnNowAndNextAndPairsReadAsSigns

set_option autoImplicit false

namespace APFSib.Counting

/-- The clock and a one-bit memory it drives by the rule `G`, from a start. -/
def driven (G : Bool → Bool → Bool) (x0 m0 : Bool) : ℕ → Bool × Bool
  | 0 => (x0, m0)
  | t + 1 => (!(driven G x0 m0 t).1, G (driven G x0 m0 t).1 (driven G x0 m0 t).2)

end APFSib.Counting
