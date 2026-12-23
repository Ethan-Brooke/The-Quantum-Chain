/-
name: APFSib_WhereARingIsAfterTheStepsOfTwoByWhoseOwnItIs
title: Where a ring is after the steps of two, by whose own it is
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from "both are there", Closet c4acdf87d, 23 December 2026, on the author's words to him of 10:05 to 10:14; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: definitions only.
statement: in words.
 after: how far a ring has turned after so many steps of each. OfNoOneAlone: any number of steps of the one can be hidden by steps of the other, and the other way.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.Everybodys

/-- Where a ring is after the first has taken `a` steps and the second `b`, if it is the first's own (`p`) or not, and the
second's own (`q`) or not. -/
def after (p q : Bool) (a b : ℕ) (x : ZMod 4) : ZMod 4 := x + (if p then (a : ZMod 4) else 0) + (if q then (b : ZMod 4) else 0)

/-- It speaks of no one alone: whatever step the one has taken, some steps of the other leave the ring as it was. -/
def OfNoOneAlone (p q : Bool) : Prop := (∀ a, ∃ b, after p q a b 0 = 0) ∧ ∀ b, ∃ a, after p q a b 0 = 0

end APFSib.Everybodys
