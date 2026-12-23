/-
name: APFVoid_OneRingsStateAndTwoOutputsThatAgreeOnOneRingAndDifferOnAnother
title: One ring's state, and two outputs that agree on one ring and differ on another
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the Paper 5 merge and paid rereads, Closet void/paper5-merge-rereads, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 ringAt: the two outputs of a ring. spin: what a hold does to one ring. mixed: agreement on some ring and difference on another. relative: one ring read against another.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheMergedRunOfManyMembersItsMeasuredBillAndAPairInEitherOrder
import Theorems.Thm_APFVoid_in_Sibs_one_run_an_opposite_pair_adds_nothing_to_the_measured_bill_and_like_members_add_and_a_paid_reread_tells_the_two_orders_of_a_pair_apart

set_option autoImplicit false

namespace Astra.MergePersistence

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.K1OnNRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K2OneRun APFSib.K1Experiments

open Astra.MergeReread

variable {n : ℕ}

def ringAt (o : Outs n) (i : Fin n) := (o (i,false),o (i,true))

def spin (b c : Bool) (v : Bool × Bool) :=
  if b then (xor v.2 c,xor v.1 (!c)) else (xor v.1 c,xor v.2 c)

def mixed {k : ℕ} (o p : Outs k) : Prop :=
  (∃ i,ringAt o i = ringAt p i) ∧ ∃ i,ringAt o i ≠ ringAt p i

def relative (ref v : Bool × Bool) := against ref.1 ref.2 v.1 v.2

variable (m : Made)

end Astra.MergePersistence
