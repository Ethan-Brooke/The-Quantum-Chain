/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_WaysOnAGrid
title: The total, over all the ways of a given number of steps along the rows and columns of a square grid, of a quantity read at the end of the way
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 06:19 HST: "Need to look at this more carefully" (of the round cone and the
 three ways out this seat put to him after pass 57). Paper 6 Supplement v2.26:923-962: the correlation cost
 is the least cost over admissible paths, and the metric is "the Hessian of" the cost "with respect to
 velocity", a second-order quantity. Paper 0 v6.3.2:3487: stage 4 is said of "the squared germ". The other
 seat's work on ways (passes 135 to 140) and the author's ruling of 2026-11-19 05:17 HST, read as records;
 nothing is imported from them.
standing: SUPPLIED. Bare data: a square grid, four steps, every way counted once. It meets no declared form
 and is not derived from the eight. No way carries a sign here.
statement: totalOverWays n f a adds up f at the end of the way, over every way of n steps from a, a step
 being one along a row or a column in either direction. With f always one it is the number of ways.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.Ways

/-- The total of `f` at the end of the way, over all ways of `n` steps from `a`. -/
def totalOverWays : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ
  | 0, f, a => f a
  | n + 1, f, a =>
    totalOverWays n f (a.1 + 1, a.2) + totalOverWays n f (a.1 - 1, a.2) +
      totalOverWays n f (a.1, a.2 + 1) + totalOverWays n f (a.1, a.2 - 1)

end APFPaper6.Ways
