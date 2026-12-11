/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
title: A hold is a run of knocks: the knock on a place's two outputs, done some number of times
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 09:20 Pacific: "I rule that a hold is the
 occupant's own step of re-entry" (record 122). Read with Sib's second seat of 09:10, part 3b: a hold is a knock
 or a run of knocks. The knock on a place's two outputs as the builder's file of 4 December types it (the K2
 end): the first output reads the second turned over, and the second reads the first; it is the step the
 modulator takes when its input is crossed from a held state (row 416), on its two outputs.
status: A RULING TYPED. Record 122, read as above. Its scope, by 16 November 19:24 HST with record 114: steps
 of re-entry that turn nothing drawn. The scope is not in the type; it is said where the definition is used.
statement: knock is the knock on a place's two outputs. IsRunOfKnocks h says that h is the knock done some
 number of times.
note: Two definitions. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFPaper5.K2.RunOfKnocks

/-- The knock on a place's two outputs: the first reads the second turned over, and the second reads the
first. -/
def knock (x : Bool × Bool) : Bool × Bool := (!x.2, x.1)

/-- Record 122: a hold is the occupant's own step of re-entry, read as a run of knocks: the knock done some
number of times. -/
def IsRunOfKnocks (h : Bool × Bool → Bool × Bool) : Prop := ∃ n : ℕ, h = knock^[n]

end APFPaper5.K2.RunOfKnocks
