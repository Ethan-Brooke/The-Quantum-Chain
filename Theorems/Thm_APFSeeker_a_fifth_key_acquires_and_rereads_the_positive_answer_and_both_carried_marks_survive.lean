/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_a_fifth_key_acquires_and_rereads_the_positive_answer_and_both_carried_marks_survive
title: The fresh forward make rereads and closes on the full input alone at whole five addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: The fresh forward make rereads and closes on the full input alone at whole five addresses. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_full_services_cost_four_and_the_written_and_final_classes_now_differ

set_option autoImplicit false

namespace Seeker.Witness271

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

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

open Seeker.Fork240 (launchRun finish keptTask echoOn admitsReadout)

theorem wholeProbe (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    (∃ z, Executes step (checked m e) (src m) z) ↔ e = false := by
  have L := (physical m e).2.2.2.2.2
  obtain ⟨_,r,_,_,v⟩ := serves C hc hr m e
  have eq := (admitsReadout r.1).trans (signal _ _ _ v)
  exact (exists_congr (fun z => Start256.splitAfter L Fork240.readout z)).trans eq

theorem offered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    InClass C gTwo (src m) ⟨gTwo,checked m e⟩ ↔ e = false ∧ 5 ≤ cap C gTwo := by
  change ((∃ z, Executes step (checked m e) (src m) z) ∧
    calibration gTwo (charge (checked m e)) ≤ cap C gTwo) ↔ _
  rw [wholeProbe C hc hr,(routePrice C hc hr m e).2,amounts.2]

theorem dark (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    ¬ runs hit (joined (ready (atGate m true))) :=
  fun h => (by decide : true ≠ false)
    ((signal _ _ _ (serves C hc hr m true).2.2.2.2).mp h)

theorem extending (C : NNReal) (hr : Respects C) (x y : Room)
    (base : history C hr x Coupling.trial y keys 3)
    (yes : runs hit (joined y)) (on : y.1.1 slot = true) :
    let s := joined y
    let z := doneRoom y
    z.1.1 extra = true ∧ z.1.1 slot = true ∧
    Executes step probe s (act hit s) ∧ Executes step next y z ∧
    Executes step Fork240.readout x z ∧ satisfies C hr z := by
  intro s z
  have p : Executes step probe s (act hit s) := ⟨_,⟨yes,rfl⟩,_,⟨echoOn _,rfl⟩,rfl⟩
  have read : Executes step Fork240.readout x z :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,launchRun base.1,p⟩,(finish _).1⟩
  have run : Executes step next y z :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(Fork240.freeHops y).2.2.2.2.1,p⟩,(finish _).1⟩
  refine ⟨echoOn s,?_,p,run,read,keptTask C hr y z base.2.1 ?_ rfl⟩
  · change Function.update y.1.1 extra true slot = true
    rw [Function.update_of_ne (by decide : slot ≠ extra)]
    exact on
  · change Function.update y.1.1 extra true Write259.key = y.1.1 Write259.key
    rw [Function.update_of_ne (by decide : Write259.key ≠ extra)]

theorem acquire (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := atGate m false
    let y := ready x
    let s := joined y
    let z := doneRoom y
    s.1.1 extra = false ∧ z.1.1 extra = true ∧ z.1.1 slot = true ∧
    Executes step probe s (act hit s) ∧ Executes step next y z ∧
    history C hr (src m) (checked m false) z five 5 := by
  intro x y s z
  obtain ⟨_,base,_,_,v⟩ := serves C hc hr m false
  have yes : runs hit s := (signal _ _ _ v).mpr rfl
  have blank : (written x).1.1 extra = false :=
    Bool.eq_false_iff.mpr (fun t => (by decide : ¬ (extra = Write259.key ∨ extra = slot))
      ((book m false extra).mp t))
  obtain ⟨lit,saved,p,run,read,task⟩ := extending C hr x y base yes
    ((book m false slot).mpr (Or.inr rfl))
  have full : Executes step (checked m false) (src m) z :=
    (Start256.splitAfter (physical m false).2.2.2.2.2 Fork240.readout z).mpr read
  have paid := (routePrice C hc hr m false).2
  exact ⟨blank,lit,saved,p,run,full,task,paid,Relative225.price C _ _ _ full _ paid _ amounts.2⟩

end Seeker.Witness271
