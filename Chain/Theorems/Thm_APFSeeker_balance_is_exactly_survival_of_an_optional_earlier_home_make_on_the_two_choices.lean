/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_balance_is_exactly_survival_of_an_optional_earlier_home_make_on_the_two_choices
title: With one fixed preparation balance at entry is equivalent to service surviving the earlier home make under the same wait
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: With one fixed preparation balance at entry is equivalent to service surviving the earlier home make under the same wait. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_old_address_can_screen_the_wait_but_is_not_required_to_do_so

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

open Seeker.Write259 (make)

theorem survival (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let x := start m t false
    let init := (toCorner m i true).append make
    let test := init.append ((waitFor t).append Coupling.trial)
    history C hr (src m) (through m i t) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,through m i t⟩ ∧
    charge test = keys ∧
    (InClass C gTwo (src m) ⟨gTwo,test⟩ ↔ balanced (here x)) ∧
    (balanced (here x) ↔ history C hr (src m) test (ready x) keys 3) := by
  intro x init test
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ex,inC,b,_⟩ := trial C hc hr m i t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,z,h,j,d,no,bad⟩ := screen C hc hr m i
  refine ⟨ex,inC,?_⟩
  rw [b]
  unfold test init x
  cases t
  · refine ⟨d,iff_of_false bad (by decide),iff_of_false (by decide) ?_⟩
    exact fun r => no ⟨_,r.1⟩
  · have hn := h
    rw [z] at hn
    exact ⟨h.2.2.1,iff_of_true j rfl,iff_of_true rfl hn⟩

end Seeker.Balance268
