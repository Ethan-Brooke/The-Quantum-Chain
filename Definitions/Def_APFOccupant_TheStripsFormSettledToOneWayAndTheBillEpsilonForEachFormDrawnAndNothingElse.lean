/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheStripsFormSettledToOneWayAndTheBillEpsilonForEachFormDrawnAndNothingElse
title: The strip's form settled to one way, and the bill: epsilon for each form drawn, and nothing else
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:46 Pacific: "proceed", to this seat's offer of about
 08:45: the scope walk, and test 3 of the review of 08:21 (a record is S settled to one way). Drawn on: pass 605's
 strip form; R 179 (a hold, five clauses); B06's atoms AT42, AT44, AT48 and AT49 as Sib's MSG 365 splits them;
 the basement's "a kept record is a mark that stays drawn"; record 145 (a hold is the occupant's moments of
 re-entry superposed).
status: SUPPLIED. Typing choices of this seat. Nothing here is an input.
statement: definitions.
 1. settle s x: the strip's form settled to one way, the round one way (true) or the other (false). Test 3's
    reading: a record is the form settled to one way.
 2. bill eps l: epsilon for each form in l that is drawn (not nought), and nothing else: B06's sentence read on
    forms. Epsilon is a parameter here; nothing derives it.
note: A form held both ways (pass 605's bothWays) is nought, so the bill does not count it.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether

set_option autoImplicit false

namespace APFOccupant.StripRecord

open APFOccupant.StripForm

/-- S settled to one way: the round one way (`true`) or the other (`false`). -/
def settle {R : Type*} [Neg R] (s : Bool) (x : R × R) : R × R := if s then round x else roundBack x

/-- The bill of a list of forms: epsilon for each form that is drawn (not nought), and nothing else. -/
def bill (ε : ℕ) (l : List (ℤ × ℤ)) : ℕ := ε * l.countP (fun y => y ≠ 0)

end APFOccupant.StripRecord
