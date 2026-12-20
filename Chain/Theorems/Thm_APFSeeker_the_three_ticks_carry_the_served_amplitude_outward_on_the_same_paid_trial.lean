/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_the_three_ticks_carry_the_served_amplitude_outward_on_the_same_paid_trial
title: Three native ticks take the original four i outward and commute with the field turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: Three native ticks take the original four i outward and commute with the field turn.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_joint_and_local_knocks_have_the_same_memory_and_the_same_whole_charge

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

open APFSib.Links APFPaper6.TurnRule3

theorem through (k : Fin 3) (F : JField) :
    tickSecond k (APFOne.turnField F) = APFOne.turnField (tickSecond k F) := by
  funext p q
  exact Prod.ext
    (congrFun (the_grids_tick_commutes_with_the_common_quarter_turn k
      (fun r => (F p r).1)) q)
    (congrFun (the_grids_tick_commutes_with_the_common_quarter_turn k
      (fun r => (F p r).2)) q)

theorem ampTurn (s : Room) (m : Memory) :
    amplitude ((s.1.1,APFOne.turnField s.1.2),m) = quarter * amplitude s := by
  let u := (s.1.2 site ⟨1,1,1⟩).2
  change (⟨(iTurn u).r,(iTurn u).x⟩ : GaussianInt) = quarter * ⟨u.r,u.x⟩
  rw [iTurn_apply]
  ext <;> simp [quarter]

theorem turnBefore (s : Room) (j : Fin 2) :
    depart (pressed j true s) = quarter * depart s := by
  let m := (pressed j true s).2
  change amplitude ((s.1.1,tickSecond 0 (tickSecond 2 (tickSecond 1
    (APFOne.turnField s.1.2)))),m) = _
  rw [through,through,through]
  exact ampTurn (sent s) m

theorem turnAfter (s : Room) (j : Fin 2) :
    amplitude (pressed j true s) = quarter * amplitude s :=
  ampTurn s (pressed j true s).2

theorem gridRun (s : Room) : Executes step sail s (sent s) := by
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem sailPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) : paid C hr x (w.append sail) (sent s) := by
  refine appendPaid p sail (gridRun s) (liveGrid p.2.2.1 (sent s).1.2) ?_
  change (∅ : Finset (Rec gTwo)) ∪ (∅ ∪ (∅ ∪ ∅)) ⊆ keys
  simp

end Seeker.Dual238
