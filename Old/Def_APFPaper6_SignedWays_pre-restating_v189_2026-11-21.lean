/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_SignedWays
title: A supplied rule in which ways cancel, on a line, a square grid and a cubic grid: every record hands on to a neighbour, none waits in place, and what stood two records back enters reversed, once for each direction squared
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 06:32 HST (08:32 by his clock): "figure this out", to this seat's question
 "Is the cone of light the edge of what can be reached, or a round cone inside it?".
 Def_APFPaper6_WaysOnAGrid (pass 58: ways counted once each spread as the square root of the number of
 steps). The author's ruling of 2026-11-19 05:17 HST as recorded by the other seat: where two ways meet, a
 way taken once fully round counts as its reverse. This file does NOT type that ruling. Its rule is the
 standard second-order scheme for a wave on a grid at the setting where no term waits in place; the
 reversal two records back is put in by hand.
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight or from any
 ruling. It is here to test one thing: whether ways that cancel, on a plain grid with neighbours only and
 whole numbers, spread at a rate and round.
statement: signedTotal1, signedTotal2 and signedTotal3 give the total of f against the rule after t
 records from a, in one, two and three directions of space. At no record it is f at a. At one record it
 is the total of f over the neighbours of a. After that it is the total over the neighbours of the value
 one record back, less the value two records back taken once, four times and nine times.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.SignedWays

/-- One direction of space. -/
def signedTotal1 : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, a => f a
  | 1, f, a => f (a + 1) + f (a - 1)
  | t + 2, f, a => signedTotal1 (t + 1) f (a + 1) + signedTotal1 (t + 1) f (a - 1) - signedTotal1 t f a

/-- Two directions of space. -/
def signedTotal2 : ℕ → (ℤ × ℤ → ℤ) → ℤ × ℤ → ℤ
  | 0, f, a => f a
  | 1, f, a => f (a.1 + 1, a.2) + f (a.1 - 1, a.2) + f (a.1, a.2 + 1) + f (a.1, a.2 - 1)
  | t + 2, f, a =>
    signedTotal2 (t + 1) f (a.1 + 1, a.2) + signedTotal2 (t + 1) f (a.1 - 1, a.2) +
      signedTotal2 (t + 1) f (a.1, a.2 + 1) + signedTotal2 (t + 1) f (a.1, a.2 - 1) -
      4 * signedTotal2 t f a

/-- Three directions of space. -/
def signedTotal3 : ℕ → (ℤ × ℤ × ℤ → ℤ) → ℤ × ℤ × ℤ → ℤ
  | 0, f, a => f a
  | 1, f, a =>
    f (a.1 + 1, a.2.1, a.2.2) + f (a.1 - 1, a.2.1, a.2.2) + f (a.1, a.2.1 + 1, a.2.2) +
      f (a.1, a.2.1 - 1, a.2.2) + f (a.1, a.2.1, a.2.2 + 1) + f (a.1, a.2.1, a.2.2 - 1)
  | t + 2, f, a =>
    signedTotal3 (t + 1) f (a.1 + 1, a.2.1, a.2.2) + signedTotal3 (t + 1) f (a.1 - 1, a.2.1, a.2.2) +
      signedTotal3 (t + 1) f (a.1, a.2.1 + 1, a.2.2) + signedTotal3 (t + 1) f (a.1, a.2.1 - 1, a.2.2) +
      signedTotal3 (t + 1) f (a.1, a.2.1, a.2.2 + 1) + signedTotal3 (t + 1) f (a.1, a.2.1, a.2.2 - 1) -
      9 * signedTotal3 t f a

end APFPaper6.SignedWays
