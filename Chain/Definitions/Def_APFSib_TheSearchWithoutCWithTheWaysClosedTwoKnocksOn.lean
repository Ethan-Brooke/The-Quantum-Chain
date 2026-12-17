/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_TheSearchWithoutCWithTheWaysClosedTwoKnocksOn
title: The search without C with the ways closed two knocks on: every way read has its way two knocks on read, and
 the knocks are runs, each step to any next state the points so far allow
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 21:33 Pacific, "Proceed" (a direction; not a ruling), on Sib's offer in
 MSG 474's report: type, without C, that the twins alone force eight. A search of this seat's, written to be run
 by the kernel (decide +kernel); nothing here is trusted: the theorem file proves that it finds every network that
 halves, is read by two marks in quarter turns and has every mark's twin two knocks on.
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem files.
statement: in words.
 1. searchFromTwins n rests: some sorted list of the other ways, with the four ways sorted in, has every way's way
    two knocks on in it (twinsOk), its held points are feasible, and its knocks, as runs, are found (dfsNext).
    It is searchFrom with twinsOk in place of countsOk.
 2. searchNextTwins n: the same over all sorted lists of the other ways.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksAsRunsEachStepToAnyNextStateThePointsAllow
import Definitions.Def_APFSib_EveryMarkHasItsTwinTwoKnocksOnAndTheSearchWithTheWaysClosedTwoKnocksOn

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. The search without C with the ways closed two knocks on, over a given list of the other ways. -/
def searchFromTwins (n : ℕ) (rests : List (List ℕ)) : Bool :=
  rests.any fun rest =>
    twinsOk (withTheFour rest) &&
      (feasibleNext n (heldPtsNext fun c => stateOf (withTheFour rest) (c % 4)) &&
        dfsNext n (fun c => stateOf (withTheFour rest) (c % 4)) (4 * 2 ^ n + 4) 0
          (stateOf (withTheFour rest) 0) [stateOf (withTheFour rest) 0]
          (heldPtsNext fun c => stateOf (withTheFour rest) (c % 4)))

/-- 2. The search without C with the ways closed two knocks on. -/
def searchNextTwins (n : ℕ) : Bool := searchFromTwins n (sortedLists (n - 4) 0)

end APFSib.EightMarks
