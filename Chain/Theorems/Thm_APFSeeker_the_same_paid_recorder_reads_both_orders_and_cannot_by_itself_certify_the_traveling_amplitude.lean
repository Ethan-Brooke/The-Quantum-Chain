/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_the_same_paid_recorder_reads_both_orders_and_cannot_by_itself_certify_the_traveling_amplitude
title: One unchanged paid recorder gives the product after either order and also after the bypass
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: One unchanged paid recorder gives the product after either order and also after the bypass.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_either_order_transmits_the_product_while_a_local_replacement_keeps_the_literal_memory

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

theorem flipPair (a b : Signs) : result false b a = result false a b := by
  rw [oriented,oriented]
  exact mul_comm (localNumber a) (localNumber b)

theorem atTheMarks (y : Room) (k j : Fin 2) (ne : k ≠ j) (a b : Signs)
    (u : signAt y k = a) (v : signAt y j = b) :
    reading (finish false y) = result false a b := by
  rw [valueStored,onPair,← u,← v]
  fin_cases k <;> fin_cases j
  · exact (ne rfl).elim
  · rfl
  · exact flipPair _ _
  · exact (ne rfl).elim

theorem oneRecorder {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j)
    (a b : Signs) (e : Bool) :
    let y := landed k j a b e s
    paid C hr x ((w.append (trip k j a b e)).append (recorder false)) (finish false y) ∧
    (finish false y).1 = y.1 ∧
    reading (finish false y) = result false a b ∧
    reading (finish false y) = offeredNumber y j * offeredNumber y k := by
  intro y
  obtain ⟨q,u,v,d,f,_⟩ := secondLeg p h k j ne a b e
  have z := atTheMarks y k j ne a b u v
  refine ⟨recordPaid q false,rfl,z,?_⟩
  change offeredNumber y k = localNumber a at d
  change offeredNumber y j = localNumber b at f
  rw [z,d,f]
  exact oriented false a b

theorem matched {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j)
    (a b : Signs) :
    let y := landed k j a b true s
    amplitude (finish false y) = 2 * reading (finish false y) := by
  intro y
  have z : reading (finish false y) = result false a b :=
    (oneRecorder p h k j ne a b true).2.2.1
  have v : amplitude y = 2 * localNumber a * localNumber b :=
    (secondLeg p h k j ne a b true).2.2.2.2.2
  change amplitude y = _
  rw [v,z,oriented]
  change _ = 2 * (localNumber b * localNumber a)
  ring

theorem bypass {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j)
    (a b : Signs) :
    let y := finish false (landed k j a b true s)
    let z := finish false (landed k j a b false s)
    y.1.1 = z.1.1 ∧ y.2 = z.2 ∧ reading y = reading z ∧
    (amplitude z = 2 * reading z ↔ b = origin) := by
  intro y z
  have mem := sameReceiver k j a b s
  have read : reading y = reading z :=
    (oneRecorder p h k j ne a b true).2.2.1.trans (oneRecorder p h k j ne a b false).2.2.1.symm
  refine ⟨mem.2.1,?_,read,?_⟩
  · exact congrArg (runWire twoModulators.dims (storeWire none)) mem.1
  · have v : amplitude y = 2 * reading y := matched p h k j ne a b
    rw [← read,← v,eq_comm]
    exact choiceMatters p h k j ne a b

end Seeker.Dual238
