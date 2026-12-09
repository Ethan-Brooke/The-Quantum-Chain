/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFSib_APeriodTwoFluxPatternOddAndMixedSquaresItsPriceOneRecordForEachSquareCarryingALoopAndOneOddSquareTheRestNought
title: A period-two flux pattern, four loop counts, one for each square of a two-by-two cell: odd, mixed, its price
 (one record for each square carrying a loop), and one odd square with the rest nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's MSG 244 (10:55 Pacific, 8 December 2026), her TubeCheck/LeastFlux.lean, sha256
 6eafdab7cfc131e728fccc378df605cf530d75ca9730df103c14aa1869ffa229, carried here in tree form: its four definitions
 moved word for word into this file, its theorems into the file beside it. She wrote it on the author's word to her,
 10:50: "least flux can be drived from a2", which is relayed and not a ruling at this seat.
status: SUPPLIED definitions. That "mixed" is the condition for the complex unit on the period-two family is Sib's
 MSG 243, by script. That "price" is A2's price for links, one record for each square carrying a loop, is a reading
 of B06 for loops (Sib's 244, section 3, item 3).
statement: definitions only, and no claim.
 1. odd c: c is one or three.
 2. mixed a b c d: some of the four counts odd and some not.
 3. price a b c d: the number of the four counts that are not nought.
 4. oneOddSquare a b c d: one count odd and the other three nought.
note: Plain arithmetic on four numbers modulo four. Beside the chain. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFSib.LeastFlux

/-- Odd: a quarter turn one way or the other. -/
def odd (c : ZMod 4) : Bool := c == 1 || c == 3

/-- A period-two flux pattern is four loop counts `(a, b, c, d)`, one for each square of a two-by-two cell.
Mixed: some squares odd and some not, MSG 243's condition for the complex unit on this family. -/
def mixed (a b c d : ZMod 4) : Bool := (odd a || odd b || odd c || odd d) && !(odd a && odd b && odd c && odd d)

/-- The price under A2: one record for each square that carries a loop. -/
def price (a b c d : ZMod 4) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1) + (if d = 0 then 0 else 1)

/-- One odd square and the rest nought: the tube form at one of the four squares of the cell, in either hand. -/
@[reducible] def oneOddSquare (a b c d : ZMod 4) : Prop :=
  (odd a ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ odd b ∧ c = 0 ∧ d = 0) ∨
    (a = 0 ∧ b = 0 ∧ odd c ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ odd d)

end APFSib.LeastFlux
