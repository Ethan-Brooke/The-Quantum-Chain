/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_the_receiver_interchanges_the_two_interiors_without_changing_the_task_or_the_paid_set
title: The original receiver can exchange two interiors on its old keys while retaining the full task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: The original receiver can exchange two interiors on its old keys while retaining the full task.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_ReuseOfOneAnswerInTwoOrdersOnHeldSigns

set_option autoImplicit false

namespace Seeker.Join235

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
open Seeker.Hand234

theorem swapAt (s : Room) :
    context89 (swapped s).2 0 = context89 s.2 1 ∧
    context89 (swapped s).2 1 = context89 s.2 0 := by
  have p : (firstOf (swapped s).2).2 = (secondOf s.2).2 := by
    funext i
    fin_cases i <;> rfl
  have q : (secondOf (swapped s).2).2 = (firstOf s.2).2 := by
    funext i
    fin_cases i <;> rfl
  constructor
  · change readsCell (firstOf (swapped s).2) = readsCell (secondOf s.2)
    unfold readsCell
    rw [p]
  · change readsCell (secondOf (swapped s).2) = readsCell (firstOf s.2)
    unfold readsCell
    rw [q]

theorem exchangePaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) : paid C hr x (w.append exchange) (swapped s) := by
  apply appendPaid p
  · exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  · have own : drawn (swapped s) := fun _ => rfl
    refine ⟨Seeker.Sheet222.taskWith C hr s _ p.2.2.1.1 own,own,?_⟩
    intro j
    fin_cases j
    · change held (context89 (swapped s).2 0)
      rw [(swapAt s).1]
      exact p.2.2.1.2.2 1
    · change held (context89 (swapped s).2 1)
      rw [(swapAt s).2]
      exact p.2.2.1.2.2 0
  · change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators swapInside)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Dispatch.wireCost _

theorem feedPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (left : Bool) :
    paid C hr x (w.append (if left then exchange else .nil gTwo)) (feed left s) ∧
    (feed left s).1 = s.1 ∧
    (signAt (feed left s) 0,signAt (feed left s) 1) =
      inputPair left (signAt s 1) (signAt s 0) := by
  cases left
  · refine ⟨?_,rfl,rfl⟩
    exact appendPaid p (.nil gTwo) rfl p.2.2.1 (Finset.empty_subset _)
  · refine ⟨exchangePaid p,rfl,?_⟩
    change (signAt (swapped s) 0,signAt (swapped s) 1) = (signAt s 1,signAt s 0)
    simp only [signAt,(swapAt s).1,(swapAt s).2]

end Seeker.Join235
