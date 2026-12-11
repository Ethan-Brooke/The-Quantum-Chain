/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_WaysByTheirHeadings3
title: Data for the grid with three directions: the unit of a heading; and the number and the last heading of a way given as a list of records, each record a kind and the heading taken, for any rule that gives a corner number to a kind, a heading before and a heading after
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TotalsOverWaysByEndHeading3 (pass 119), whose totals multiply a way's corner
 numbers with the latest on the left; this file writes one way out by its list of records.
 Def_APFPaper6_TheKeptRule3 (pass 67) and Def_APFPaper6_AxisOrderFamily (2026-11-19), whose corner
 numbers are the two rules the theorem file reads this for. The author, 2026-11-20 14:53 HST:
 "Yes, dive quantum and gauge implications for both", to this seat's question "Shall I tee up the
 choice between the two rules, now that this is known?"
standing: SUPPLIED. Bare data. It meets no declared form. No earlier definition is changed or removed.
statement: headUnit h is the number with no plain part whose three other parts are the heading h:
 the unit of that heading. wayNumG c h ms is the number of the way that starts with the heading h and
 whose records are listed in ms, first record first, each record a kind and the heading taken at it:
 the product of the corner numbers c kind (heading before) (heading after), the latest on the left;
 with no records it is the plain number one. wayEndG h ms is the heading the way ends with.
 A kind is whatever the rule needs to know of a record. For the rule with six headings there is one
 kind. For the rule now on file a kind is three whole numbers, as in cornerNumF.
-/
import Definitions.Def_APFPaper6_TotalsOverWaysByEndHeading3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The unit of a heading: no plain part, and the heading as the other three parts. -/
def headUnit (h : Heading) : Num4 := along 0 1 (headVec h)

/-- The number of a way from the heading `h` through the listed records, the latest corner number
on the left. -/
def wayNumG {K : Type} (c : K → Heading → Heading → Num4) : Heading → List (K × Heading) → Num4
  | _, [] => ⟨1, 0, 0, 0⟩
  | h, km :: ms => qmul (wayNumG c km.2 ms) (c km.1 h km.2)

/-- The heading a way ends with. -/
def wayEndG {K : Type} : Heading → List (K × Heading) → Heading
  | h, [] => h
  | _, km :: ms => wayEndG km.2 ms

end APFPaper6.TurnRule3
