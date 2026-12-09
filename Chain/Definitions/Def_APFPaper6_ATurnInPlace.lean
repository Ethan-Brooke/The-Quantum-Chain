/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_ATurnInPlace
title: A turn in place: the product of a number at a place with a turning number from the near side; the held state of the K layer that a number at a place is; and the same turn written on a held state
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:42 HST, to this seat's question "Shall I test it: type that a hold
 at one place gives a one-heading start its second part, keeps the weight and costs nothing?": "Yes".
 A direction; no ruling. SUPPLIED by this seat: all three definitions. Def_APFPaper6_PlaceAsCarrier
 (pass 81), whose heldOf reads four whole numbers at a place as two held components of the K layer;
 Def_APFPaper6_OneAxisRule, whose onFirstAxis sets the sign of the fourth part.
consumes_inputs: none.
statement: turnInPlace u q is the product of u and q with u on the near side. heldOfNum q is the
 held state with first component the plain and first parts of q and second component the second
 part of q and minus its third. heldTurn p0 p1 p2 p3 h is the held state got from h by the map
 that turnInPlace is when read through heldOfNum, written out for real numbers.
not_claimed: that a turn in place is a hold of the K layer, or is admitted by anything in the
 inputs. That it is done at one place and not at others by anything in the rule.
-/
import Definitions.Def_APFPaper6_PlaceAsCarrier
import Definitions.Def_APFPaper5_K3_HeldMaps

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

/-- A turn in place by the number `u`: the product from the near side. -/
def turnInPlace (u q : Num4) : Num4 := qmul u q

/-- The held state of the K layer that a number at a place is, read along the first axis. -/
def heldOfNum (q : Num4) : Held2 := heldOf q.r q.x q.y (-q.z)

/-- The turn in place written on a held state of the K layer. -/
def heldTurn (p0 p1 p2 p3 : ℝ) (h : Held2) : Held2 :=
  ⟨p0 * h.a1 - p1 * h.a2 - p2 * h.b1 + p3 * h.b2, p0 * h.a2 + p1 * h.a1 - p2 * h.b2 - p3 * h.b1,
    p0 * h.b1 + p1 * h.b2 + p2 * h.a1 + p3 * h.a2, p0 * h.b2 - p1 * h.b1 + p2 * h.a2 - p3 * h.a1⟩

end APFPaper6.TurnRule3
