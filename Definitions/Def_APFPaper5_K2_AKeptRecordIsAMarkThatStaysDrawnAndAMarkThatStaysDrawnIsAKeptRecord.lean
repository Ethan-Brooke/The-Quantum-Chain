/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_AKeptRecordIsAMarkThatStaysDrawnAndAMarkThatStaysDrawnIsAKeptRecord
title: A kept record is a mark that stays drawn, and a mark that stays drawn is a kept record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 10:48 Pacific: "i rule that a kept record is a
 mark that stays drawn and that that a mark that stays drawn is also a kept record" (record 124). The first
 half is the installed sentence of the basement block of revision 2026-11-28.1, and the author's yes of 25
 November 19:44. The second half is new: the installed sentence read the other way. Asked of the author by this
 seat at 10:44, after Sib's page of 10:17 (her row 455, statements 11 to 13, and her reading of 10:07).
status: A RULING TYPED. Record 124, both halves at once: a trace of values keeps a record exactly when it stays
 drawn. Said of traces of one mark's value; which traces are an output's is said where the definition is used.
statement: StaysDrawn f says that the trace f reads marked at every step. KeepsRecord f is record 124: the
 trace keeps a record exactly when it stays drawn.
note: Two definitions. No cost is in the type: B06 gives the cost of a record, not this ruling. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/

set_option autoImplicit false

namespace APFPaper5.K2.KeptRecord

/-- A mark that stays drawn: a trace of one mark's value that reads marked at every step. -/
def StaysDrawn (f : Nat → Bool) : Prop := ∀ t : Nat, f t = true

/-- Record 124: a kept record is a mark that stays drawn, and a mark that stays drawn is a kept record. A
trace keeps a record exactly when it stays drawn. -/
def KeepsRecord (f : Nat → Bool) : Prop := StaysDrawn f

end APFPaper5.K2.KeptRecord
