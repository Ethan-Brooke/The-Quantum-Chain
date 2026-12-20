/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_original_service_reopens_after_two_first_way_laps_at_the_same_three_keys
title: A second first-way lap restores a live pair and the unchanged service runs with the entire three-key bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: A second first-way lap restores a live pair and the unchanged service runs with the entire three-key bill. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_first_way_laps_return_the_localized_pair_to_home
import Theorems.Thm_APFSeeker_the_prewrite_test_keeps_the_full_task_and_the_exact_spent_union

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

theorem nonzero (j : Joint2) (h : j ≠ zeroJ) : joint (-16,0) j ≠ zeroJ := by
  intro e
  apply h
  have aux (a : Num4) (ha : num (-16,0) a = ⟨0,0,0,0⟩) : a = ⟨0,0,0,0⟩ := by
    have r := congrArg Num4.r ha
    have x := congrArg Num4.x ha
    have y := congrArg Num4.y ha
    have z := congrArg Num4.z ha
    simp [num,cmul] at r x y z
    apply Num4.ext <;> simp [r,x,y,z]
  exact Prod.ext (aux _ (congrArg Prod.fst e)) (aux _ (congrArg Prod.snd e))

theorem reopened (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := start m true false
    let y := start m true true
    let t := afterLap true y
    let z := afterLap true t
    let j := gainPair false (here x)
    let two := (lap true).append (lap true)
    let run := (Home263.toStart m true true).append (two.append Coupling.trial)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (Home263.toStart m true true) (src m) y ∧
    Executes step (lap true) y t ∧ Executes step (lap true) t z ∧
    charge two = ∅ ∧ here (six t) = zeroJ ∧
    (¬ ∃ a, Executes step Coupling.trial t a) ∧
    here (six z) = joint (-16,0) j ∧ gainPair false (here (six z)) ≠ zeroJ ∧
    InClass C gTwo z sameWord.val ∧ history C hr z Coupling.trial (ready z) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six z) (written z) ∧
    history C hr (src m) run (ready z) keys 3 ∧ InClass C gTwo (src m) ⟨gTwo,run⟩ := by
  intro x y t z j two run
  obtain ⟨a,b,c,d,_,_,_,_,_,_,r,s,_⟩ := Raw267.earlier C hc hr m true
  have loc : y.1.2 = onlyAtJ site site j := rfl
  have live : j ≠ zeroJ := Home263.earlyOpen m true
  have first : here (six t) = zeroJ := Balance268.emptyAfter y j loc
  have closed : ¬ ∃ u, Executes step Coupling.trial t u := by
    rintro ⟨u,h⟩
    have e := Balance268.needs h
    rw [first] at e
    exact e rfl
  have second : here (six z) = joint (-16,0) j := secondReturn y j loc
  have ok : gainPair false (here (six z)) ≠ zeroJ := by
    rw [second,CornerScalar.project]
    exact nonzero j live
  obtain ⟨adm,service,write⟩ := Source241.fullRun C hc hr z ok
  have e : Executes step (lap true) y t := FieldLap130.run true y
  have f : Executes step (lap true) t z := FieldLap130.run true t
  have go : Executes step two y z := (executes_append step _ _ _ _).mpr ⟨_,e,f⟩
  have free : charge two = ∅ := by
    unfold two
    rw [charge_append,FieldLap130.cost,Finset.empty_union]
  have total : Executes step run (src m) (ready z) :=
    (executes_append step _ _ _ _).mpr ⟨_,d,(executes_append step _ _ _ _).mpr ⟨_,go,service.1⟩⟩
  have cost : charge run = keys := by
    unfold run
    rw [charge_append,charge_append,free,Finset.empty_union,← charge_append]
    exact r.2.2.1
  have bill := Relative225.price C _ _ _ total keys cost 3 Fork240.basic
  exact ⟨a,b,c,d,e,f,free,first,closed,second,ok,adm,service,write,
    ⟨total,service.2.1,cost,bill⟩,bill.2.1.mpr (r.2.2.2.2.1.mp s)⟩

end Seeker.Remainder269
