/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_two_executed_choices_have_equal_paid_futures_exactly_when_the_receiver_bits_agree
title: The original whole prefix and an arbitrary future read exactly the stored bits at equal grid and book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The original whole prefix and an arbitrary future read exactly the stored bits at equal grid and book. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_paid_future_reads_each_stored_bit_without_spending_a_fourth_key

set_option autoImplicit false

namespace Seeker.Close318

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem withBits (p : Persistence307.paid C hr x w s) (q : Persistence307.paid C hr x v t)
    (g : s.1 = t.1) (lit : ∀ j, value (s.2.1 j) = value (t.2.1 j)) :
    future C x w v ↔ bit s = bit t := by
  constructor
  · intro eq
    funext i
    apply Bool.eq_iff_iff.mpr
    exact (test p i).symm.trans ((eq (Cells151.readCell (.inr i))).trans (test q i))
  · intro h j u
    have m : APFOne.ReturnTest.agrees s t := ⟨g,lit,congrFun h⟩
    rw [p.2.2.2.2.2 u,q.2.2.2.2.2 u]
    exact and_congr (Return297.moves u m).2 Iff.rfl

end Seeker.Close318
