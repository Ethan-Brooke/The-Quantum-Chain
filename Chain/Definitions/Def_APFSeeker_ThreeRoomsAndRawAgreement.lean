/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_ThreeRoomsAndRawAgreement
title: The two raw turn alternatives and the unturned control agree at every unchanged cell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: The two raw turn alternatives and the unturned control agree at every unchanged cell.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_one_unchanged_serving_process_reaches_both_exchange_related_cuts_with_a_common_paid_separator

set_option autoImplicit false

namespace Seeker.Keep233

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

/-- Agreement of the first two literal trees forces the control to have that very tree. -/
def pin (a b c : Form) : Prop := a = b → c = a

def pins {d : Nat × Nat} (a b c : APFMark.Listed.St d) : Prop :=
  (∀ i, pin (a.1 i) (b.1 i) (c.1 i)) ∧ ∀ i, pin (a.2 i) (b.2 i) (c.2 i)

def triangle {g : Ctx} (x y z : St g) : Prop :=
  x.1 = y.1 ∧ z.1 = x.1 ∧ pins x.2 y.2 z.2

def reading (s : Room) : GaussianInt := productReading (joint s.2)

end Seeker.Keep233
