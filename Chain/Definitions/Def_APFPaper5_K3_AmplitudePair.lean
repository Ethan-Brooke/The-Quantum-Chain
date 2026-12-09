/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K3_AmplitudePair
title: Pairs composed as turns compose, and the double of a pair
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFPaper5_K3_two_mark_turn (turn_compose). Ordinary mathematics.
standing: DEFINITIONS in pure arithmetic. Nothing here is ledger data.
statement: pairMul p q is the pair of the turn by p followed by the turn by q. double p is p composed with
 itself: the pair (p.1 * p.1 - p.2 * p.2, p.1 * p.2 + p.2 * p.1).
-/
import Mathlib.Data.Real.Basic

set_option autoImplicit false
namespace APFPaper5.K3

/-- Two pairs composed as turns compose. -/
def pairMul (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- A pair composed with itself. -/
def double (p : ℝ × ℝ) : ℝ × ℝ := pairMul p p

end APFPaper5.K3
