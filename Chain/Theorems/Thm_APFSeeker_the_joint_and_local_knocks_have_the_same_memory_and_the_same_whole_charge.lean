/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_the_joint_and_local_knocks_have_the_same_memory_and_the_same_whole_charge
title: The two ways to knock both rings give the very same marks on the original bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: The two ways to knock both rings give the very same marks on the original bill.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TwoChoicesForEachHeldTurnAndTheThreeTickFieldReading

set_option autoImplicit false

namespace Seeker.Dual238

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
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)

theorem liveGrid {C : NNReal} {hr : Respects C} {s : Room} (h : live C hr s)
    (F : JField) : live C hr ((s.1.1,F),s.2) := by
  refine ⟨?_,h.2⟩
  intro t ht
  have ok := h.1 t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val ((s.1.1,F),s.2) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact ok
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
    exact ok

theorem bothCost : charge (firstBeat true) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.knockBoth (0,0)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  intro r h
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
  rw [keys,ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem beatPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (e : Bool) :
    paid C hr x (w.append (firstBeat e)) (beat e s) := by
  have h := turnPaid (turnPaid p 1) 0
  cases e
  · unfold firstBeat
    simp only [Bool.false_eq_true, ↓reduceIte, ← Word.append_assoc]
    exact h
  · apply appendPaid p _ _ (liveGrid h.2.2.1 (APFOne.turnField s.1.2)) bothCost
    exact ⟨beat true s,⟨trivial,rfl⟩,rfl⟩

theorem pressPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) (e : Bool) :
    paid C hr x (w.append (press j e)) (pressed j e s) := by
  unfold press
  rw [← Word.append_assoc,← Word.append_assoc,← Word.append_assoc]
  exact turnPaid (turnPaid (turnPaid (beatPaid p e) j) j) j

theorem pressReading (s : Room) (h : ∀ j, held (context89 s.2 j)) (k : Fin 2)
    (e : Bool) : signAt (beat e s) k = spin (signAt s k) := by
  change signAt (after 0 (after 1 s)) k = _
  fin_cases k
  · exact (signTurn (after 1 s) (heldAfter 1 s.2 h) 0).trans
      (congrArg spin (signOther s 1 0 (by decide)))
  · exact (signOther (after 1 s) 0 1 (by decide)).trans (signTurn s h 1)

end Seeker.Dual238
