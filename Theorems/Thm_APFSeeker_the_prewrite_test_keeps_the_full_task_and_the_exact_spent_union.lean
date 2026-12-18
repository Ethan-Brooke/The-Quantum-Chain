/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_prewrite_test_keeps_the_full_task_and_the_exact_spent_union
title: The test inserted immediately before the writer succeeds only on the ordinary route and pays the full union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: The test inserted immediately before the writer succeeds only on the ordinary route and pays the full union. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_continuation_distinguishes_the_two_actual_inputs_to_the_same_writer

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

theorem priceSame (m : Memory) (e : Bool) :
    charge (offered m e) = charge (Home263.route m true e) := by
  rw [offered,Home263.route,Coupling.trial,test,charge_append,charge_append,
    charge_append (lap true),FieldLap130.cost,Finset.empty_union,← charge_append,← charge_append]

theorem boundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    let x := start m true e
    let v := incoming m true e
    let w := written (start m true false)
    let f := ready (start m true false)
    let original := Home263.route m true e
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial f keys 3 ∧
    Executes step (Home263.toStart m true e) (src m) x ∧
    Executes step Coupling.motion x v ∧
    step gTwo gTwo (TurnWriter.writer site) v w ∧
    history C hr (src m) original f keys 3 ∧ InClass C gTwo (src m) ⟨gTwo,original⟩ ∧
    cls C w = (alignTwo C hr site).carrier ∧
    charge (offered m e) = keys ∧
    ((∃ z, Executes step test v z) ↔ e = false) ∧
    ((∃ z, Executes step (offered m e) (src m) z) ↔ e = false) ∧
    (InClass C gTwo (src m) ⟨gTwo,offered m e⟩ ↔ e = false) ∧
    (e = false → history C hr (src m) (offered m e) (ready (start m false false)) keys 3) := by
  intro x v w f original
  obtain ⟨a,b,c,d,g,h,i,j,_,_,r,s,t,_,u,k⟩ := Raw267.earlier C hc hr m e
  have cost := (priceSame m e).trans r.2.2.1
  have sep : (∃ z, Executes step test v z) ↔ e = false := by
    cases e
    · exact iff_of_true ⟨_,laterSucceeds C hc hr m⟩ rfl
    · exact iff_of_false (earlyFails m) (by decide)
  have run (z : Room) : Executes step (offered m e) (src m) z ↔ Executes step test v z := by
    rw [offered,Start256.splitAfter d,Start256.splitAfter i]
  have ex : (∃ z, Executes step (offered m e) (src m) z) ↔ e = false :=
    (exists_congr run).trans sep
  have full (he : e = false) :
      history C hr (src m) (offered m e) (ready (start m false false)) keys 3 := by
    have pass : Executes step test v (ready (start m false false)) := by
      unfold v
      rw [he]
      exact laterSucceeds C hc hr m
    have success := (run _).mpr pass
    have keep := (Home263.service C hc hr m false false).2.1.2.1
    exact ⟨success,keep,cost,Relative225.price C _ _ _ success keys cost 3 Fork240.basic⟩
  rw [k] at h r
  rw [u] at j t
  exact ⟨a,b,c,g,h,d,i,j,r,s,t,cost,sep,ex,
    ⟨fun ok => ex.mp ok.1,fun he => (full he).2.2.2.2.1.mpr (r.2.2.2.2.1.mp s)⟩,full⟩

end Seeker.Remainder269
