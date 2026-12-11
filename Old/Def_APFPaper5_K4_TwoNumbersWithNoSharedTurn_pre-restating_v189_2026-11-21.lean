/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper5_K4_TwoNumbersWithNoSharedTurn
title: A small joint with no shared quarter turn: two numbers, each with its rate, held together as four reals, with a quarter turn of each and the operations that go with both
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: This seat's Def_APFPaper5_K4_TwoSheets of 2026-11-13, of which this is the corner where both
 things have gained a side. The author's word of 2026-11-20 07:02 HST: "Proceed".
status: SUPPLIED. A model built to FAIL: it is what two things would hold after both gain a side if
 they shared no quarter turn. Nothing here is a declared input, and nothing says a composite is this.
statement: Apart is four reals: the coordinates of one-and-one, turned-and-one, one-and-turned,
 turned-and-turned. apartTurn1 and apartTurn2 are the quarter turns of the first and of the second
 number. apartStart is one-and-one. IsApartOp F says F is additive, homogeneous, and goes with both
 quarter turns.
-/
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Real.Basic

set_option autoImplicit false
namespace APFPaper5.K4

/-- Two numbers, each with its rate, held together with no shared quarter turn: four reals. -/
abbrev Apart : Type := ℝ × ℝ × ℝ × ℝ

/-- The quarter turn of the first number. -/
def apartTurn1 (v : Apart) : Apart := (-v.2.1, v.1, -v.2.2.2, v.2.2.1)

/-- The quarter turn of the second number. -/
def apartTurn2 (v : Apart) : Apart := (-v.2.2.1, -v.2.2.2, v.1, v.2.1)

/-- The joint state everything is built from: one and one. -/
def apartStart : Apart := (1, 0, 0, 0)

/-- An operation of this small joint: additive, homogeneous, and going with both quarter turns. -/
def IsApartOp (F : Apart → Apart) : Prop :=
  (∀ x y : Apart, F (x + y) = F x + F y) ∧ (∀ (c : ℝ) (x : Apart), F (c • x) = c • F x) ∧
    (∀ x : Apart, apartTurn1 (F x) = F (apartTurn1 x)) ∧
    (∀ x : Apart, apartTurn2 (F x) = F (apartTurn2 x))

end APFPaper5.K4
