/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_after_one_fixed_wire_the_whole_paid_future_classifies_exactly_the_joint_product
title: On a common grid the complete paid future after one fixed wire agrees exactly for equal original products
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: On a common grid the complete paid future after one fixed wire agrees exactly for equal original products.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_the_only_admitted_offer_keeps_the_full_task_and_the_complete_three_key_union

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

theorem guardPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (u : Signs) :
    (InClass C gTwo x ⟨gTwo,w.append (checkWord u)⟩ ↔ reading s = decode u) ∧
    charge (w.append (checkWord u)) = keys := by
  have k : charge (w.append (checkWord u)) = keys := by
    rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr (guardCost u)]
  have ok := p.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at ok
  rw [p.2.2.2.1] at ok
  refine ⟨?_,k⟩
  rw [p.2.2.2.2.2 (checkWord u),guardRuns,Finset.union_eq_left.mpr (guardCost u),
    and_iff_left ok,← correct s,injective.eq_iff]

theorem quotient {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) :
    (∀ (k : Ctx) (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(w.append (storeWord none)).append u⟩ ↔
      InClass C gTwo y ⟨k,(v.append (storeWord none)).append u⟩) ↔ reading s = reading t := by
  obtain ⟨a,da⟩ := fixedPaid p
  obtain ⟨b,db⟩ := fixedPaid q
  constructor
  · intro all
    have eq := all gTwo (checkWord (code s))
    rw [(guardPaid a _).1,(guardPaid b _).1,da,db,correct] at eq
    exact (eq.mp rfl).symm
  · exact fun h _ u => forwardSuffix a b (storeAgrees s t g h) u

theorem uniqueOffer {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) :
    (∃! u : Signs, InClass C gTwo x ⟨gTwo,w.append (offer u)⟩) ∧
    paid C hr x (w.append (offer (code s))) (stored (some (code s)) s) ∧
    reading (stored (some (code s)) s) = reading s := by
  have yes := (offered p (code s)).2 (correct s).symm
  refine ⟨⟨code s,yes.1.2.1,?_⟩,yes⟩
  intro u e
  exact injective (((offered p u).1.mp e).symm.trans (correct s).symm)

theorem literalFuture {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) (h : reading s = reading t) {k : Ctx} (u : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,(w.append (offer (code s))).append u⟩ ↔
    InClass C gTwo y ⟨k,(v.append (offer (code t))).append u⟩ := by
  rw [(uniqueOffer p).2.1.2.2.2.2.2 u,(uniqueOffer q).2.1.2.2.2.2.2 u,(exactRoom s t g).mpr h]

end Seeker.Keep233
