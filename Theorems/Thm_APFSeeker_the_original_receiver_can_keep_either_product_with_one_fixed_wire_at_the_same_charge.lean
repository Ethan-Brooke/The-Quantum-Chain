/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_the_original_receiver_can_keep_either_product_with_one_fixed_wire_at_the_same_charge
title: One native wire for each reading with no intermediate reflection command at either original ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: One native wire for each reading with no intermediate reflection command at either original ring.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSignTestsAndTwoNativeRecorders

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

theorem viewGrid (diff : Bool) (s : Room) : (view diff s).1 = s.1 := by
  cases diff <;> rfl

theorem viewSigns (diff : Bool) (s : Room) :
    signAt (view diff s) 0 = signAt s 0 ∧
    signAt (view diff s) 1 = if diff then opposite (signAt s 1) else signAt s 1 := by
  cases diff <;> exact ⟨rfl,rfl⟩

theorem viewAnswer (diff : Bool) (s : Room) :
    reading (view diff s) = onPair (result diff) s := by
  rw [multiply,(viewSigns diff s).1,(viewSigns diff s).2]
  rfl

theorem fused (diff : Bool) (s : Room) :
    runWire twoModulators.dims (writeSigns diff) s.2 = (finish diff s).2 := by
  cases diff
  · rfl
  · exact APFMark.Wired.one_wire_after_another_is_a_wire _ subSign (storeWire none) s.2

theorem executesRecorder (diff : Bool) (s : Room) :
    Executes step (recorder diff) s (finish diff s) := by
  refine ⟨finish diff s,⟨trivial,?_⟩,rfl⟩
  exact Prod.ext (viewGrid diff s) (fused diff s).symm

theorem costs (diff : Bool) : charge (recorder diff) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (writeSigns diff))) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem valueStored (diff : Bool) (s : Room) :
    reading (finish diff s) = onPair (result diff) s :=
  (storedReading (view diff s)).trans (viewAnswer diff s)

theorem recordPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (diff : Bool) :
    paid C hr x (w.append (recorder diff)) (finish diff s) := by
  have task : satisfies C hr (view diff s) := by
    cases diff
    · exact p.2.2.1.1
    · exact Seeker.Sheet222.taskWith C hr s _ p.2.2.1.1 (fun i => by
        fin_cases i
        · exact p.2.2.1.2.1 0
        · exact p.2.2.1.2.1 1)
  exact appendPaid p _ (executesRecorder diff s) (recordLive _ task none).1 (costs diff)

end Seeker.Hand234
