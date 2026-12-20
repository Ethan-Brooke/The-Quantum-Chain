/-
APF Foundation Ledger — private research, Sib
name: APFSib_ExchangingTheTwoMembersLeavesTheJointUpToACommonQuarterTurn
title: Exchanging the two members leaves the joint up to a common quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (08:14, "Ok - we can derive this: the second knock takes the reference rest the same way
 round"), after Auditor 226 showed that, under Sib 619's other hypotheses, that sentence is equivalent to P10's shared
 turn. The premise below is new here; what it would rest on (P1, call 7, and records blind to a common quarter turn)
 is stated in the theorem module's note and is not shown.
status: definitions only.
statement: Supplied definition.
 1. ExchangeUpToAQuarterTurn B: at every pair, the joint with the two members exchanged is the joint before, turned
    by some power of the quarter turn (a common phase, which no record reads).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSpanOfK1sFourRestsTheKnockOnTalliesAndTheirGaussianReading

set_option autoImplicit false

namespace APFSib.Exchange

open APFSib.Commutant

/-- 1. Exchanging the two members leaves the joint as it was, up to a power of the quarter turn, at every pair. -/
def ExchangeUpToAQuarterTurn (B : GaussianInt →+ GaussianInt →+ GaussianInt) : Prop :=
  ∀ z w, ∃ k : ℕ, B w z = turnI ^ k * B z w

end APFSib.Exchange
