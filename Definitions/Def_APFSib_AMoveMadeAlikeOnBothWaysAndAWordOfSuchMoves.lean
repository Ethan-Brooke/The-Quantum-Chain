/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_AMoveMadeAlikeOnBothWaysAndAWordOfSuchMoves
title: A move made alike on both ways of a joint, and a word of such moves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 03:57: "Keep pushing", on the exclusion route. A move of a way is the master's
 opOn A B (TwoWays): it sends the unit on the heading with the axis to A and the unit against it to B. actFirst and
 actSecond make it on one way of a joint.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs.
statement: in words.
 1. bothAlike A B J: the move opOn A B made on the second way of J and then on the first.
 2. runBoth ms J: a word of such moves, each made alike on both ways, run on J from the head of the list last.
note: Two copies of one kind are treated alike by a move made alike on both. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfAWayItsFullTurnOnTheFirstWayOfAJointAndTheJointNegated

set_option autoImplicit false

namespace APFSib.ExchangeSector

open APFPaper6.TurnRule3 APFPaper6.TwoWays

/-- 1. A move made alike on both ways. -/
def bothAlike (A B : Num4) (J : Joint2) : Joint2 := actFirst A B (actSecond A B J)

/-- 2. A word of moves, each made alike on both ways. -/
def runBoth : List (Num4 × Num4) → Joint2 → Joint2
  | [], J => J
  | m :: ms, J => bothAlike m.1 m.2 (runBoth ms J)

end APFSib.ExchangeSector
