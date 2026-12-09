/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_UnderCall33AKeptRecordOverAStretchIsAMarkThatStaysDrawnThroughTheStretch
title: Under call 33, a kept record is said of a stretch: a mark keeps a record over a stretch exactly when it stays
 drawn through it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 12:12 Pacific: "good, proceed as advised on the open
 calls" (record 125). Call 33, way (b): a kept record is said stretch by stretch; a mark drawn through a rest keeps
 a record there, and a knock that turns it ends that record. Record 124 (10:48): a kept record is a mark that stays
 drawn, and a mark that stays drawn is a kept record. Sib's reading of call 16, MSG 195.
status: A RULING TYPED. Record 124 read by stretches, as call 33 rules. The whole-run form of row 459 is this form
 over every stretch.
statement: StaysDrawnOn f b e says the trace f reads marked at every step from b up to, not including, e.
 KeepsRecordOn f b e is record 124 under call 33: the trace keeps a record over that stretch exactly when it stays
 drawn through it.
note: Two definitions. No cost is in the type. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/

set_option autoImplicit false

namespace APFPaper5.K2.KeptRecordOnAStretch

/-- A mark that stays drawn through a stretch: the trace reads marked at every step from `b` up to, not
including, `e`. -/
def StaysDrawnOn (f : Nat → Bool) (b e : Nat) : Prop := ∀ t : Nat, b ≤ t → t < e → f t = true

/-- Record 124 under call 33: a trace keeps a record over a stretch exactly when it stays drawn through it. -/
def KeepsRecordOn (f : Nat → Bool) (b e : Nat) : Prop := StaysDrawnOn f b e

end APFPaper5.K2.KeptRecordOnAStretch
