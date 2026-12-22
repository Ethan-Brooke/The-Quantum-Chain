/-
name: APFVoid_the_keeper_of_an_array_with_its_exchange_added_leaves_the_two_reference_sums_alike_for_every_later_run_when_those_sums_agree
title: The keeper of an array with its exchange added leaves the two reference sums alike for every later run when those sums agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 From any paid run of the original service with its book kept.
 1. keeps: the two adding wires, the exchange wire and the keeper are one paid run, and the cells keep the tests of the sum.
 2. common: if the two balanced rests have the same array with its exchange added, every later run is allowed after both or after neither.
note: A paid history in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHistoryThatKeepsAnArrayWithItsExchangeAdded
import Theorems.Thm_APFVoid_one_fixed_wire_hands_on_an_array_and_its_exchange_and_the_adding_wire_then_holds_their_sum_in_the_original_cells
import Definitions.Def_APFVoid_TheWireThatHandsOnAnArrayAndItsExchangeAndTheTestEachCellThenReads

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Meet317

open Seeker.Dispatch (Room)

open Seeker.Knock132 Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open APFSib.JointSheets APFSib.TwoSums

open Astra.Cancel316 Astra.SumKeeper316

private theorem finishDrawn (z : Room) : drawn (ServingMotion.finish z) := by
  intro j
  fin_cases j <;> rfl

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem keeps (p : paid C hr x w s) (book : booked s) (o : Bool) :
    Seeker.Persistence307.paid C hr x (history w o) (kept o s) ∧
    ∀ k : Fin 18, value ((kept o s).2.2 k) = signal (k.val / 4) (number o s (row k) (col k)) := by
  have a := applyWire (applyWire (make p o) balance (fun _ => rfl)) addWire (fun _ => rfl)
  have b := applyWire (applyWire a inputWire (fun _ => rfl)) addWire (fun _ => rfl)
  obtain ⟨q,g,_⟩ := preserve b (fun _ => rfl) book
  refine ⟨q,fun k => (g.2.2 k).symm.trans ?_⟩
  change value ((deliver (result o s)).2.2 k) = _
  exact (cell (result o s) k).trans (congrArg
    (fun M : JointM => signal (k.val / 4) (sym M (row k) (col k)))
    (arithmetic o s p.2.2.1.2.2).2.2.1)

private theorem compareRooms {v b : Local} {z t : Room}
    (a : Seeker.Persistence307.paid C hr x v z) (c : Seeker.Persistence307.paid C hr x b t)
    (g : z.1=t.1) (oz : drawn z) (ot : drawn t)
    (e : ∀ j : Fin 18, value (z.2.2 j) = value (t.2.2 j))
    {k : Ctx} (u : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,v.append u⟩ ↔ InClass C gTwo x ⟨k,b.append u⟩ := by
  have ag : ReturnTest.agrees z t := ⟨g,fun j => (oz j).trans (ot j).symm,e⟩
  exact (a.2.2.2.2.2 u).trans ((and_congr (Seeker.Return297.moves u ag).2 Iff.rfl).trans
    (c.2.2.2.2.2 u).symm)

private theorem keptGrid (o : Bool) (z : Room) : (kept o z).1 = z.1 := rfl

private theorem keptDrawn (o : Bool) (z : Room) : drawn (kept o z) :=
  finishDrawn (deliver (result o z))

theorem common (p : paid C hr x w s) (book : booked s)
    (same : number false s = number true s) {k : Ctx} (u : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,(history w false).append u⟩ ↔
    InClass C gTwo x ⟨k,(history w true).append u⟩ := by
  obtain ⟨a,l⟩ := keeps p book false
  obtain ⟨b,r⟩ := keeps p book true
  apply compareRooms a b ((keptGrid false s).trans (keptGrid true s).symm)
    (keptDrawn false s) (keptDrawn true s) _ u
  intro j
  exact (l j).trans ((congrArg (fun M : JointM => signal (j.val / 4) (M (row j) (col j))) same).trans (r j).symm)

end Astra.ExchangeCancel316
