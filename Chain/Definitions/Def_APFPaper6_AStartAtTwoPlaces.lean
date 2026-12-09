/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_AStartAtTwoPlaces
title: Data for a start spread over more than one place: a number at every place moved by a set step; two such added place by place; and the turned number at two places two hops apart along the second axis
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 19:29 HST, to this seat's question "Shall I run that test, to see
 whether the mark then follows the travel closely and the caps go away?": "Yes". A direction; no
 ruling. Def_APFPaper6_TheModelLaidOnTheHeadings (pass 139) and
 Def_APFPaper6_TheSpareOfANumberAtAPlace (pass 140). SUPPLIED by this seat: every definition here.
consumes_inputs: none.
standing: SUPPLIED. Bare data. It meets no declared form. No definition on file is changed.
statement: movedBy v Q is the number at every place Q, moved by the step v: at x it is what Q has
 at x less v. addedTo Q1 Q2 adds two numbers at every place, place by place.
 turnedStartAtTwoPlaces is the number with parts 1, 0, 1, 0 at the place (0, 0, 0) and at the place
 (0, 2, 0), and nothing anywhere else.
not_claimed: that a start at two places is one thing. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_TheModelLaidOnTheHeadings
import Definitions.Def_APFPaper6_TheSpareOfANumberAtAPlace

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- A number at every place, moved by a set step. -/
def movedBy (v : V3) (Q : V3 → Num4) (x : V3) : Num4 := Q ⟨x.x - v.x, x.y - v.y, x.z - v.z⟩

/-- Two numbers at every place, added place by place. -/
def addedTo (Q1 Q2 : V3 → Num4) (x : V3) : Num4 := numPlus (Q1 x) (Q2 x)

/-- The turned number at the place (0, 0, 0) and at the place (0, 2, 0). -/
def turnedStartAtTwoPlaces : V3 → Num4 :=
  addedTo (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)])
    (movedBy ⟨0, 2, 0⟩ (atEveryPlace [((0, 0, 0), ⟨1, 0, 1, 0⟩)]))

end APFPaper6.TurnRule3
