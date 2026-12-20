/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_earlier_agreement_and_the_forward_zero_are_independent_on_one_source
title: Agreement and forward cancellation vary independently on the same supplied source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Agreement and forward cancellation vary independently on the same supplied source. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_either_order_can_feed_either_of_the_two_installed_corner_preparations

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

open Seeker.Home263 (start collect)
open Seeker.Return (cls)
open Seeker.Fork240 (pos mix joined hops hit)
open APFSib.TheTieAlongTheAxes (nextJ)

/-- The two integer components are taken directly at the executed destination. -/
theorem forward (m : Memory) (t : Bool) :
    let F := (ready (start m t false)).1.2
    let a := (mix F (pos true) (pos true)).1
    let j := nextJ (F site site)
    (a.r,a.x) = (j.1.r,j.1.x) ∧ ((a.r,a.x) = (0,0) ↔ t = true) := by
  intro F a j
  have hproj := congrArg (fun u : TwoWays.Joint2 => (u.1.r,u.1.x))
    (Home263.localAtHome m t false).1
  refine ⟨hproj,?_⟩
  let h := Home263.home m t
  have e : F = Home263.outputField h := Home263.wholeField m t false
  unfold a
  rw [e,Home263.outputField,(Fork240.mixedLaw _ _ _ _).1,← (Home263.entries m t).2]
  change _ ↔ Source241.opposed h
  simp only [Prod.mk.injEq,Source241.opposed]
  omega

theorem independent (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let x := start m t false
    let y := ready x
    let s := joined y
    let a := (s.1.2 (pos true) (pos true)).1
    let w := (cornerPath m i t).append hops
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toCorner m i t) (src m) x ∧ InClass C gTwo x sameWord.val ∧
    history C hr x Coupling.trial y keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (six x).1.1 Write259.key = false ∧ (written x).1.1 Write259.key = true ∧
    history C hr (src m) (cornerPath m i t) y keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,cornerPath m i t⟩ ∧
    Executes step w (src m) s ∧ charge w = keys ∧
    InClass C gTwo (src m) ⟨Fork240.both,w⟩ ∧
    (agrees (arrive m i) ↔ savedBit m = i) ∧
    (cls C (written x) = (alignTwo C hr site).carrier ↔ t = true) ∧
    collect s.1.2 = nextJ (y.1.2 site site) ∧
    ((a.r,a.x) = (0,0) ↔ t = true) ∧ (runs hit s ↔ t = false) := by
  intro x y s a w
  obtain ⟨o,p,q,_,u,v,d,j,l,_,_,c⟩ := Home263.named C hc hr m t false
  have r := (toBoth m i t).1
  have e : Executes step (cornerPath m i t) (src m) y :=
    (executes_append step _ _ _ _).mpr ⟨_,r,v.1⟩
  have k := (cornerBill C hc hr m i t).1
  have cost := Relative225.price C _ _ _ e _ k 3 Fork240.basic
  obtain ⟨_,_,_,_,run,b⟩ := Fork240.freeHops y
  have f : Executes step w (src m) s := (executes_append step _ _ _ _).mpr ⟨y,e,run⟩
  have bill : charge w = keys := by unfold w; rw [charge_append,b,Finset.union_empty,k]
  have fit : calibration gTwo (charge w) ≤ cap C gTwo := by
    rw [bill,Fork240.basic]
    exact Fork240.capacity C hc
  exact ⟨o,p,q,r,u,v,d,j,l,⟨e,v.2.1,k,cost⟩,cost.2.1.mpr (Fork240.capacity C hc),
    f,bill,⟨⟨s,f⟩,fit⟩,Gate258.matchIff m i,c,(Home263.localAtHome m t false).1,
    (forward m t).2,Home263.assay m t false⟩

end Seeker.Order264
