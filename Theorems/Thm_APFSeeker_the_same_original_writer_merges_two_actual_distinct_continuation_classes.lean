/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_same_original_writer_merges_two_actual_distinct_continuation_classes
title: Two different original B01 classes immediately before the writer reach the identical room and finish
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: Two different original B01 classes immediately before the writer reach the identical room and finish. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_decoder_of_the_written_room_restores_the_two_actual_continuation_answers
import Theorems.Thm_APFSeeker_the_entire_delayed_home_entry_is_supplied_by_the_complement

set_option autoImplicit false

namespace Seeker.Remainder269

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

theorem merge (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let u := incoming m true false
    let v := incoming m true true
    let x := start m true false
    let y := start m true true
    let w := written x
    let f := ready x
    charge test = keys ∧
    InClass C gTwo u ⟨gTwo,test⟩ ∧ ¬ InClass C gTwo v ⟨gTwo,test⟩ ∧
    cls C u ≠ cls C v ∧
    step gTwo gTwo (TurnWriter.writer site) u w ∧
    step gTwo gTwo (TurnWriter.writer site) v w ∧
    rest u.1.2 ≠ rest v.1.2 ∧
    written y = w ∧ ready y = f ∧
    history C hr (src m) (Home263.route m true false) f keys 3 ∧
    history C hr (src m) (Home263.route m true true) f keys 3 ∧
    history C hr (src m) (offered m false) (ready (start m false false)) keys 3 := by
  intro u v x y w f
  have cost : charge test = keys := by
    have ok := Coupling.cost.2.1
    rw [Coupling.trial,charge_append,Coupling.cost.1,Finset.empty_union] at ok
    rw [test,charge_append,FieldLap130.cost,Finset.empty_union,ok]
  obtain ⟨_,_,_,_,_,_,_,_,a,p,_,_,_,_,_,b⟩ := boundary C hc hr m false
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := boundary C hc hr m true
  have yes : InClass C gTwo u ⟨gTwo,test⟩ :=
    (Relative225.price C _ _ _ (laterSucceeds C hc hr m) keys cost 3 Fork240.basic).2.1.mpr
      (a.2.2.2.2.1.mp p)
  have no : ¬ InClass C gTwo v ⟨gTwo,test⟩ := fun h => earlyFails m h.1
  have sep : cls C u ≠ cls C v := fun eq => no ((Source241.sameAt C eq test).mp yes)
  obtain ⟨d,e,_,r,_,_⟩ := lostField C hc hr m
  obtain ⟨g,h⟩ := Home263.omission m true
  exact ⟨cost,yes,no,sep,d,e,r,g,h,a,c,b rfl⟩

end Seeker.Remainder269
