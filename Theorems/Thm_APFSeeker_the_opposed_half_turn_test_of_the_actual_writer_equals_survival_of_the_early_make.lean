/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_opposed_half_turn_test_of_the_actual_writer_equals_survival_of_the_early_make
title: The opposed half turn criterion agrees with survival of the early make on precisely the two tested schedules
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The opposed half turn criterion agrees with survival of the early make on precisely the two tested schedules. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_balance_agrees_with_the_designated_class_on_the_two_arrivals_but_not_by_orientation_alone
import Theorems.Thm_APFSeeker_balance_is_exactly_survival_of_an_optional_earlier_home_make_on_the_two_choices
import Theorems.Thm_APFSeeker_the_opposed_projection_of_the_half_twisted_product_and_its_rotated_value
import Definitions.Def_APFSib_AMoveMadeAlikeOnBothWaysAndAWordOfSuchMoves

set_option autoImplicit false

namespace Seeker.Balance268

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open APFSib.ExchangeSector (bothAlike)
open APFPaper6.TwoWays (actFirst actSecond opOn)
open Seeker.Write259 (make)

theorem rotated (j : Joint2) :
    bothAlike ⟨0,0,1,0⟩ ⟨-1,0,0,0⟩ (gainPair false j) =
      gainPair false (joint (-1,0) (swapJ j)) := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [bothAlike,actFirst,actSecond,opOn,gainPair,joint,num,cmul,nadd,swapJ]

theorem atWriter (x : Room) :
    let j := here (written x)
    bothAlike ⟨0,0,1,0⟩ ⟨-1,0,0,0⟩ j = j ↔ swapJ j = joint (-1,0) j := by
  have e : here (written x) = gainPair false (here (six x)) := by
    unfold here
    rw [Raw267.writerAction,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    rfl
  intro j
  unfold j
  rw [e,rotated]
  exact Raw267.halfTest _

theorem criterion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let x := start m t false
    let j := here (written x)
    let test := ((toCorner m i true).append make).append ((waitFor t).append Coupling.trial)
    history C hr (src m) (through m i t) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,through m i t⟩ ∧
    charge test = keys ∧
    (InClass C gTwo (src m) ⟨gTwo,test⟩ ↔ balanced (here x)) ∧
    (InClass C gTwo (src m) ⟨gTwo,test⟩ ↔
      bothAlike ⟨0,0,1,0⟩ ⟨-1,0,0,0⟩ j = j) ∧
    (InClass C gTwo (src m) ⟨gTwo,test⟩ ↔ cls C (written x) = (alignTwo C hr site).carrier) := by
  intro x j test
  obtain ⟨a,b,c,e,_⟩ := survival C hc hr m i t
  obtain ⟨f,g⟩ := agreement C hc hr m t
  exact ⟨a,b,c,e,e.trans (g.trans (atWriter x).symm),e.trans f⟩

end Seeker.Balance268
