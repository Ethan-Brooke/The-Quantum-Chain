/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_OrderCone
title: The cone of a record read from an order of records alone, what it is to be inside it, and what it is for a placing of one order in another to hold everything between
inputs_revision: 2026-11-18.3 (no declared input is consumed; the three predicates are said of any partial order)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-18 23:14 to 23:24 PST: "time is realted to the speed of light. thats why its so
 constant - its an artifact of the refresh rate of distinction"; "moving observers get the same c is special
 relativity"; "yes, density is going to fall out of this"; "full throttle attack". Paper 6 v3.20:536-552 (the
 order of irreversible records is to fix the cones; Hawking-King-McCarthy and Malament imported). Paper 3
 v3.23:1693 ("the order in which commitments are made is time itself"). Codebank apf/extensions.py,
 check_L_HKM_causal_geometry (its docstring asks the order to be dense) and apf/spacetime.py,
 check_Delta_ordering (three supplied events; denseness is not among its checks).
standing: three predicates, typed by this seat so that the author's idea can be tested. They state no input
 and adopt no reading. That the order of records is the order of cause is Paper 6's identification and is
 not made here.
statement: OnCone x y says x is before y and any two records between them are ordered. InsideCone x y says
 x is before y and some two records between them are not ordered. HoldsAllBetween e says of a placing e of
 one order in another that every record of the larger order lying between two placed records is itself a
 placed record.
reading: no observer and no speed is named. The cone is read from which records are before which.
-/
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Interval.Set.Defs

set_option autoImplicit false
namespace APFPaper6.OrderCone

/-- `y` is on the cone of `x`: `x` is before `y`, and any two records between them are ordered. -/
def OnCone {E : Type*} [PartialOrder E] (x y : E) : Prop :=
  x ≤ y ∧ IsChain (· ≤ ·) (Set.Icc x y)

/-- `y` is inside the cone of `x`: `x` is before `y`, and some two records between them are not
ordered. -/
def InsideCone {E : Type*} [PartialOrder E] (x y : E) : Prop :=
  x ≤ y ∧ ¬ IsChain (· ≤ ·) (Set.Icc x y)

/-- A placing of one order in another holds everything between: every record of the larger order
lying between two placed records is a placed record. -/
def HoldsAllBetween {E F : Type*} [PartialOrder F] (e : E → F) : Prop :=
  ∀ (x y : E) (p : F), e x ≤ p → p ≤ e y → ∃ z : E, e z = p

end APFPaper6.OrderCone
