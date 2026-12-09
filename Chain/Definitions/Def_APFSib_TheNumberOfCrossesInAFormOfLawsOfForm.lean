/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_TheNumberOfCrossesInAFormOfLawsOfForm
title: The number of crosses in a form of Laws of Form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-06 10:19 Pacific: "do 12 then continue into the rest of the book -
 lets get it 100% into lean." A direction; not a ruling. The source: G. Spencer-Brown, Laws of Form, Julian
 Press 1972, Chapter 2, the fifth canon (printed page 10), where a step is said to be taken toward simplicity
 or away from it. SUPPLIED by this seat: the count, as the measure of simplicity the canon speaks of. The
 forms are the archive's (Def_LawsOfForm_Arithmetic), byte for byte.
status: A definition only. No theorem. Used by this seat's file on Chapters 2 to 5 to show that a simplifying
 step never adds a cross, so the steps back named by the fifth canon are not simplifying steps.
statement: crosses a is the number of crosses written in the form a: none in the blank, one more than its
 content for a cross, and the sum for two forms side by side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

namespace APFSib.LawsOfFormCount

open LawsOfForm

/-- The number of crosses written in a form. -/
def crosses : Form → Nat
  | .blank => 0
  | .cross a => crosses a + 1
  | .beside a b => crosses a + crosses b

end APFSib.LawsOfFormCount
