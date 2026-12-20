/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_original_first_write_reaches_its_designated_class_from_a_mixed_input
title: The original designated writer takes a fresh mixed field on the two lap history and records only its odd part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The original designated writer takes a fresh mixed field on the two lap history and records only its odd part. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_home_pair_returns_before_any_projection_by_the_writer
import Theorems.Thm_APFSeeker_both_ordinary_incoming_pairs_have_both_exchange_parts

set_option autoImplicit false

namespace Seeker.Raw267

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

open Seeker.Order264 (toCorner)

theorem oddPart (r : D) (t : Bool) :
    let j := arrival r t
    joint (2,0) (gainPair false j) = jadd j (joint (-1,0) (swapJ j)) ↔ t = true := by
  rcases r with ⟨u,v⟩
  cases t <;> cases u <;> cases v <;> decide

theorem mixed (m : Memory) (t : Bool) :
    let x := start m t false
    let v := incoming m t false
    ¬ definite (here x) ∧ ¬ fieldSign x.1.2 ∧
    ¬ definite (here v) ∧ ¬ fieldSign v.1.2 := by
  intro x v
  have a : ¬ definite (here x) := by
    rw [beforeService]
    exact (rawMixed (reference m) t).1
  have b : ¬ definite (here v) := by
    rw [beforeWrite]
    exact (rawMixed (reference m) t).2
  exact ⟨a,fun p => a (diagonal p),b,fun p => b (diagonal p)⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let x := start m t false
    let v := incoming m t false
    let w := written x
    let j := here v
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toCorner m i t) (src m) x ∧ InClass C gTwo x sameWord.val ∧
    history C hr x Coupling.trial (ready x) keys 3 ∧
    Executes step Coupling.motion x v ∧ step gTwo gTwo (TurnWriter.writer site) v w ∧
    v.1.1 Write259.key = false ∧ w.1.1 Write259.key = true ∧
    history C hr (src m) (cornerPath m i t) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,cornerPath m i t⟩ ∧
    ¬ definite j ∧ ¬ fieldSign v.1.2 ∧
    here w = gainPair false j ∧ here w ≠ zeroJ ∧
    (joint (2,0) (here w) = jadd j (joint (-1,0) (swapJ j)) ↔ t = true) ∧
    (fieldSign w.1.2 ↔ t = true) ∧
    (swapJ (here w) = joint (-1,0) (here w) ↔ t = true) ∧
    (cls C w = (alignTwo C hr site).carrier ↔ t = true) := by
  intro x v w j
  obtain ⟨o,p,q,a,u,h,b,k,l,r,g,_,_,_,_,c,_⟩ := Order264.independent C hc hr m i t
  have cut : j = arrival (reference m) t := beforeWrite m t false
  have use : w.1.2 = onlyAtJ site site (gainPair false j) := writerAction x
  have hereEq : here w = gainPair false j := by
    rw [here,use,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  have f := (mixed m t).2.2
  refine ⟨o,p,q,a,u,h,Run128.sixRun x,b,k,l,r,g,f.1,f.2,hereEq,?_,?_,?_,?_,c⟩
  · rw [hereEq,cut]
    exact (projected _ _).1
  · rw [hereEq,cut]
    exact oddPart _ _
  · rw [use,localized,cut]
    exact (projected _ _).2.2.2
  · rw [hereEq,cut]
    exact (projected _ _).2.2.1

end Seeker.Raw267
