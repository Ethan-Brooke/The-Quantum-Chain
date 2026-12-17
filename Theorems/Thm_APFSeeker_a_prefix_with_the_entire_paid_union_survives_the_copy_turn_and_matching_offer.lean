/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_a_prefix_with_the_entire_paid_union_survives_the_copy_turn_and_matching_offer
title: The copy each native turn and the same successful guard preserve full service and the three key union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: The copy each native turn and the same successful guard preserve full service and the three key union.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_a_symmetric_read_of_the_two_copies_and_their_actual_native_actions

set_option autoImplicit false

namespace Seeker.Self232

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

theorem certify (C : NNReal) (hr : Respects C) (x : Room) (w : Word Fr gTwo gTwo) (z : Room)
    (e : Executes step w x z) (ok : live C hr z) (cost : charge w = keys)
    (capOK : calibration gTwo keys ≤ cap C gTwo) : paid C hr x w z := by
  refine ⟨e,⟨⟨z,e⟩,?_⟩,ok,cost,?_,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rwa [cost]
  · intro ε
    change ε * calibration gTwo (charge w) = 3 * ε
    rw [cost,ServingMotion.exact_bill site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ e,cost]

theorem appendPaid {C : NNReal} {hr : Respects C} {x y z : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w y) (v : Word Fr gTwo gTwo)
    (ev : Executes step v y z) (ok : live C hr z) (c : charge v ⊆ keys) :
    paid C hr x (w.append v) z := by
  have capOK := p.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at capOK
  rw [p.2.2.2.1] at capOK
  apply certify C hr x _ z ((executes_append step w v x z).mpr ⟨y,p.1,ev⟩) ok _ capOK
  rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr c]

theorem copyPaid {C : NNReal} {hr : Respects C} {x s : Room}
    (p : paid C hr x serveThenSettle89 s) : paid C hr x ready (twins s) := by
  have d := (copied s).2.2
  apply appendPaid p prepare ⟨twins s,⟨trivial,rfl⟩,rfl⟩ _ probeCosts.1
  refine ⟨taskWith C hr s (twins s).2 p.2.2.1.1 d,d,?_⟩
  intro j
  rw [(copied s).2.1 j]
  exact p.2.2.1.2.2 0

theorem turnPaid {C : NNReal} {hr : Respects C} {x y : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w y) (k : Fin 2) : paid C hr x (w.append (nativeWord k)) (after k y) := by
  obtain ⟨task,own,h⟩ := p.2.2.1
  apply appendPaid p _ (nativeRuns k y) _ (nativeCost k)
  refine ⟨keepTask C hr k y own task,?_,heldAfter k y.2 h⟩
  have a := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells y.2
  have same : (afterMem k y.2).1 = y.2.1 := by
    fin_cases k
    · exact a.1
    · exact a.2
  change ∀ i, value ((afterMem k y.2).1 i) = true
  rw [same]
  exact own

theorem readPaid {C : NNReal} {hr : Respects C} {x y : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w y) (yes : payYes y) :
    paid C hr x (w.append probe) (readAt y) := by
  apply appendPaid p _ ((runsIff y (readAt y)).mpr ⟨yes,rfl⟩) _ probeCosts.2
  have d : drawn (readAt y) := fun j => (answerHere y j).mpr yes
  refine ⟨taskWith C hr y (readAt y).2 p.2.2.1.1 d,d,?_⟩
  rw [(kept y).2.2.1]
  exact p.2.2.1.2.2

theorem permission {C : NNReal} {hr : Respects C} {x y : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w y) :
    (InClass C gTwo x ⟨gTwo,w.append probe⟩ ↔ payYes y) ∧
    charge (w.append probe) = keys := by
  have cost : charge (w.append probe) = keys := by
    rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr probeCosts.2]
  refine ⟨⟨?_,fun a => (readPaid p a).2.1⟩,cost⟩
  intro a
  obtain ⟨⟨v,e⟩,_⟩ := (p.2.2.2.2.2 probe).mp a
  exact ((runsIff y v).mp e).1

end Seeker.Self232
