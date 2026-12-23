/-
name: APFVoid_TheCheckOfTheBookAtEveryCutOfTheUnknockedRun
title: The check of the book at every cut of the unknocked run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 shifted, advance, moveSet: a room knocked, a room one fragment on, and the chosen rings one fragment on. checks: the book reads marked under the carried knock at every cut.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFVoid_a_knock_before_a_delivery_and_the_carried_knock_after_it_have_the_same_records_the_same_bill_and_every_later_run_alike

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

def shifted (m : Made) {g : ℕ} (S : Fin (g+1) → Bool) (x : StM m g) : StM m g :=
  (m.act g (knock S) x.1,x.2)

def advance (m : Made) : {g h : ℕ} → Fr g h → StM m g → StM m h
  | _,_,.hold t,x => (m.act _ t x.1,x.2)
  | _,_,.draw i,x => (x.1,insert i x.2)

def moveSet : {g h : ℕ} → Fr g h → (Fin (g+1) → Bool) → Fin (h+1) → Bool
  | _,_,.hold t,S => fun j => S (t.σ j)
  | _,_,.draw _,S => S

/-- Check the current book under the routed knock before each next step and
    at the terminal cut. This uses the base word and its raw states alone. -/
def checks (m : Made) : {g h : ℕ} → Word Fr g h → (Fin (g+1) → Bool) → StM m g → Prop
  | _,_,.nil _,S,x => valid m (shifted m S x)
  | _,_,.cons f tail,S,x => valid m (shifted m S x) ∧
      checks m tail (moveSet f S) (advance m f x)

end Astra.DeliveredKnock
