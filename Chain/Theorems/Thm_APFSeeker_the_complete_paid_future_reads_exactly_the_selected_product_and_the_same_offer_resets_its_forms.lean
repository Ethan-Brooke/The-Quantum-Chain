/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_the_complete_paid_future_reads_exactly_the_selected_product_and_the_same_offer_resets_its_forms
title: The full paid future distinguishes exactly the chosen product and optional checked replacements agree literally on its fibres
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: The full paid future distinguishes exactly the chosen product and optional checked replacements agree literally on its fibres.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_can_keep_either_product_with_one_fixed_wire_at_the_same_charge

set_option autoImplicit false

namespace Seeker.Hand234

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233

theorem commonGrid (diff : Bool) (s t : Room) (g : s.1 = t.1) :
    (view diff s).1 = (view diff t).1 := by
  rw [viewGrid,viewGrid,g]

theorem paidFutures {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) (diff : Bool) :
    (∀ (k : Ctx) (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(w.append (recorder diff)).append u⟩ ↔
      InClass C gTwo y ⟨k,(v.append (recorder diff)).append u⟩) ↔
      onPair (result diff) s = onPair (result diff) t := by
  have a := recordPaid p diff
  have b := recordPaid q diff
  constructor
  · intro all
    have eq := all gTwo (checkWord (code (finish diff s)))
    rw [(guardPaid a _).1,(guardPaid b _).1,correct,valueStored,valueStored] at eq
    exact (eq.mp rfl).symm
  · intro h
    rw [← viewAnswer,← viewAnswer] at h
    exact fun _ u => forwardSuffix a b (storeAgrees _ _ (commonGrid diff s t g) h) u

theorem literalRooms (diff : Bool) (s t : Room) (g : s.1 = t.1) :
    stored (some (code (finish diff s))) (finish diff s) =
      stored (some (code (finish diff t))) (finish diff t) ↔
    onPair (result diff) s = onPair (result diff) t := by
  rw [exactRoom (finish diff s) (finish diff t) (commonGrid diff s t g),valueStored,valueStored]

theorem oneReplacement {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) (diff : Bool) (e : onPair (result diff) s = onPair (result diff) t) :
    ∃ u z, reading z = onPair (result diff) s ∧
      paid C hr x ((w.append (recorder diff)).append (offer u)) z ∧
      paid C hr y ((v.append (recorder diff)).append (offer u)) z := by
  have a := (uniqueOffer (recordPaid p diff)).2
  have b := (uniqueOffer (recordPaid q diff)).2
  have h := (literalRooms diff s t g).mpr e
  have d := (codes _ _).mpr ((valueStored diff s).trans (e.trans (valueStored diff t).symm))
  refine ⟨_,_,a.2.trans (valueStored diff s),a.1,?_⟩
  rw [h,d]
  exact b.1

end Seeker.Hand234
