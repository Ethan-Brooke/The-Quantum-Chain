/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheActualUseOfTheOneWorld
title: The actual use of the one world: the support a protocol assigns a distinction is the set of records it keeps that read that distinction, and a protocol uses a set of records to realize a distinction exactly when that set is its support for it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 21:09 Pacific time: "Let’s close the bigger gaps". A direction. No
 ruling. Paper 1 Supplement v9.28:2624-2625, as the pull-back seat's notes quote it: the support assignment
 of a protocol is what that protocol uses to realize a distinction. The declared forms of B02 and B03 name
 "the SAME original physical records and actual use relation". B06's terms in FOUNDATION_INPUTS
 2026-11-20.2: "Draws: a protocol draws a distinction when it maintains a set of records sufficient for the
 distinction and uses it".
status: SUPPLIED definitions, put in place of the one world's `uses`, which is True everywhere (met by
 fiat). Choice, open to the author: the records a protocol uses for a distinction are exactly the records
 it keeps that read that distinction. No declared input is consumed.
statement: supportOf; usesActual.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- The support a protocol assigns a distinction: the records it keeps that read that distinction. -/
def supportOf (g : Ctx) (p : Pr g) (D : Dist g) : Set (Rec g) :=
  {r | r ∈ maint g p ∧ Reads g r D.val}

/-- A protocol uses a set of records to realize a distinction exactly when that set is its support for
it. -/
def usesActual (g : Ctx) (p : Pr g) (D : Dist g) (s : Set (Rec g)) : Prop := s = supportOf g p D

end APFOne
