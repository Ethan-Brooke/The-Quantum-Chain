/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFB02_HeldSideOrder
title: One state holds no less than another on a family, a state gains a side over another, the pattern of sides a state holds, the pattern that holds none and the pattern that holds one
inputs_revision: 2026-11-18.3. The form of B02's second sentence used with these, APFB02.EveryCombinationHeld,
 was typed at revision 2026-11-14.1; the wording of that sentence is unchanged at 2026-11-18.3. This file is
 NOT restated against the other Claude seat's bundle v54.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-18.3, B02, second sentence: "Every combination of sides of
 every finite family of distinctions is held by some potential state." The author, 2026-11-18 23:21 PST:
 "yes, density is going to fall out of this". Paper 3 v3.23:1693 (commitments are made in an order and are
 not recovered).
standing: five predicates and patterns typed by this seat to state a test. They state no input. Reading
 "holds no less" as "is later" needs that a record once made is not released, which is Paper 3's and is not
 among the eight.
statement: HoldsNoLess reads S x y says y holds the true side of every distinction of the family S whose
 true side x holds. GainsSide reads d x y says x does not hold the true side of d and y does. sidesHeld
 reads x is the pattern of sides x holds, one for each distinction. noSides is the pattern that holds no
 true side. oneSide d is the pattern that holds the true side of d and of nothing else.
-/
import Definitions.Def_APFB02_EachTakesBothSides
import Mathlib.Data.Bool.Basic

set_option autoImplicit false
namespace APFB02

/-- On the family `S`, `y` holds every true side that `x` holds. -/
def HoldsNoLess {X D : Type*} (reads : D → X → Bool) (S : Finset D) (x y : X) : Prop :=
  ∀ d ∈ S, reads d x = true → reads d y = true

/-- `y` holds the true side of `d` and `x` does not. -/
def GainsSide {X D : Type*} (reads : D → X → Bool) (d : D) (x y : X) : Prop :=
  reads d x = false ∧ reads d y = true

/-- The pattern of sides a state holds. -/
def sidesHeld {X D : Type*} (reads : D → X → Bool) (x : X) : D → Bool :=
  fun d => reads d x

/-- The pattern that holds no true side. -/
def noSides (D : Type*) : D → Bool :=
  fun _ => false

/-- The pattern that holds the true side of `d` and of nothing else. -/
def oneSide {D : Type*} [DecidableEq D] (d : D) : D → Bool :=
  fun e => decide (e = d)

end APFB02
