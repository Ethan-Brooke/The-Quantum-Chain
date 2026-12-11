/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheExpressionMarkedAtOneAssignment
title: For a list of variables and an assignment, the expression of the algebra that is marked exactly where every variable of the list is read as the assignment gives it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 05:28 Pacific time ("Yes"), to this seat's question whether to
 type the three statement files of session EthanBrooke-01WrrBvt before the world of arrangements. That
 session's intake page of 2026-11-25, file 1, whose hand proof uses such an expression.
 Def_LawsOfForm_Algebra, the archive's file, carried unchanged at pass 186. FOUNDATION_INPUTS is not
 consumed.
standing: two definitions. They are expressions of the archive's algebra and nothing else.
statement: definitions only, and no claim.
contents: someMismatch: marked exactly where some variable of the list is not read as the assignment gives
 it. exactlyAt: its crossing, marked exactly where every variable of the list is read as given.
-/
import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false
namespace APFMark

open LawsOfForm

/-- Marked exactly where some variable of the list is not read as the assignment gives it. -/
def someMismatch (b : Nat → Bool) : List Nat → Expr
  | [] => .blank
  | n :: rest => .beside (if b n then .cross (.var n) else .var n) (someMismatch b rest)

/-- Marked exactly where every variable of the list is read as the assignment gives it. -/
def exactlyAt (b : Nat → Bool) (l : List Nat) : Expr := .cross (someMismatch b l)

end APFMark
