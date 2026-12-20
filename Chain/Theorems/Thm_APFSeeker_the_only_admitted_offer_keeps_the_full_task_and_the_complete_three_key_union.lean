/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_the_only_admitted_offer_keeps_the_full_task_and_the_complete_three_key_union
title: Each product has a paid fixed wire and one matching literal replacement from any fully served held prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: Each product has a paid fixed wire and one matching literal replacement from any fully served held prefix.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_each_checked_offer_resets_both_held_interiors_and_preserves_the_product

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

theorem recordLive {C : NNReal} {hr : Respects C} (s : Room) (task : satisfies C hr s)
    (k : Option Signs) : live C hr (stored k s) ∧ reading (stored k s) = decode (k.getD (code s)) := by
  obtain ⟨own,h⟩ := forms k s
  obtain ⟨a,b⟩ := content _ _ h
  exact ⟨⟨taskWith C hr s _ task own,own,a⟩,b⟩

theorem fixedPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    paid C hr x (w.append (storeWord none)) (stored none s) ∧
    reading (stored none s) = reading s := by
  obtain ⟨a,b⟩ := recordLive s p.2.2.1.1 none
  exact ⟨appendPaid p _ ⟨_,⟨trivial,rfl⟩,rfl⟩ a (storeCost none), b.trans (correct s)⟩

theorem offered {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (u : Signs) :
    (InClass C gTwo x ⟨gTwo,w.append (offer u)⟩ ↔ reading s = decode u) ∧
    (reading s = decode u → paid C hr x (w.append (offer u)) (stored (some u) s) ∧
      reading (stored (some u) s) = reading s) := by
  have forward (h : reading s = decode u) :
      paid C hr x (w.append (offer u)) (stored (some u) s) ∧
        reading (stored (some u) s) = reading s := by
    have a := injective ((correct s).trans h)
    obtain ⟨b,c⟩ := recordLive s p.2.2.1.1 (some u)
    refine ⟨appendPaid p _ ((checked s u).mpr a) b ?_,c.trans h.symm⟩
    rw [offer,charge_append]
    exact Finset.union_subset (guardCost u) (storeCost _)
  refine ⟨⟨?_,fun h => (forward h).1.2.1⟩,forward⟩
  intro h
  obtain ⟨⟨v,e⟩,_⟩ := (p.2.2.2.2.2 (offer u)).mp h
  obtain ⟨y,f,_⟩ := (executes_append step _ _ s v).mp e
  exact (correct s).symm.trans (congrArg decode ((guardRuns s u).mp ⟨y,f⟩))

theorem exactRoom (s t : Room) (g : s.1 = t.1) :
    stored (some (code s)) s = stored (some (code t)) t ↔ reading s = reading t := by
  rw [← codes]
  constructor
  · intro e
    have a := (content _ _ (forms (some (code s)) s).2).2
    have b := (content _ _ (forms (some (code t)) t).2).2
    exact injective (a.symm.trans ((congrArg reading e).trans b))
  · intro e
    rw [e]
    exact constant _ s t g

theorem storeAgrees (s t : Room) (g : s.1 = t.1) (h : reading s = reading t) :
    ReturnTest.agrees (stored none s) (stored none t) := by
  obtain ⟨a,b⟩ := forms none s
  obtain ⟨c,d⟩ := forms none t
  refine ⟨g,fun i => (a i).trans (c i).symm,?_⟩
  intro i
  rw [b,d,(codes s t).mpr h]

theorem forwardSuffix {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (a : ReturnTest.agrees s t) {k : Ctx} (u : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,w.append u⟩ ↔ InClass C gTwo y ⟨k,v.append u⟩ := by
  have same := congrFun (ReturnTest.agree_gives_same_profile C s t a) ⟨k,u⟩
  rw [p.2.2.2.2.2 u,q.2.2.2.2.2 u]
  have sub : calibration gTwo (keys ∪ charge u) ≤ cap C gTwo →
      calibration gTwo (charge u) ≤ cap C gTwo := by
    intro h
    apply le_trans _ h
    unfold calibration
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)
  constructor
  · rintro ⟨e,b⟩
    have yes : InClass C gTwo s ⟨k,u⟩ := ⟨e,sub b⟩
    rw [same] at yes
    exact ⟨yes.1,b⟩
  · rintro ⟨e,b⟩
    have yes : InClass C gTwo t ⟨k,u⟩ := ⟨e,sub b⟩
    rw [← same] at yes
    exact ⟨yes.1,b⟩

end Seeker.Keep233
