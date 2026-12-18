/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_both_ways_can_advance_from_the_only_occupied_pair_with_the_same_kept_data
title: Both ways can advance from the sole coincident source with all the same kept data
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Both ways can advance from the sole coincident source with all the same kept data. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_earlier_agreement_and_the_forward_zero_are_independent_on_one_source
import Theorems.Thm_APFSeeker_the_corner_test_and_its_reread_keep_the_whole_bill_in_either_order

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

open Seeker.Home263 (start)
open Seeker.Return (cls)
open Seeker.Fork240 (pos joined hops hit)
open APFPaper6.TwoWaysGrid (onlyAtJ zeroJ)

theorem coincidence (m : Memory) (t : Bool) :
    let y := ready (start m t false)
    let F := y.1.2
    let j := F site site
    let a := ((joined y).1.2 (pos true) (pos true)).1
    (∀ p q, F p q ≠ zeroJ → p = site ∧ q = site) ∧
    (j.1.r,j.1.x) = (0,0) ∧ (j.2.y,j.2.z) = (0,0) ∧
    (a.r,a.x) = (-(j.1.z + j.2.x),j.1.y + j.2.r) ∧
    ((a.r,a.x) = (0,0) ↔ j.2.r = -j.1.y ∧ j.2.x = -j.1.z) := by
  intro y F j a
  let h := Home263.home m t
  have f : F = Home263.outputField h := Home263.wholeField m t false
  have k : j = Fork240.raw (4*h.1.z) (-4*h.1.y) (4*h.2.x) (-4*h.2.r) := by
    rw [show j = F site site from rfl,f,Home263.outputField,Fork240.seed,onlyAtJ,
      if_pos ⟨rfl,rfl⟩]
  have b : (a.r,a.x) = (-(j.1.z + j.2.x),j.1.y + j.2.r) := by
    change ((Fork240.mix F (pos true) (pos true)).1.r,
      (Fork240.mix F (pos true) (pos true)).1.x) = _
    rw [k,f,Home263.outputField,(Fork240.mixedLaw _ _ _ _).1]
    apply Prod.ext
    · simp only [Fork240.raw]
      ring
    · rfl
  refine ⟨?_,by rw [k]; rfl,by rw [k]; rfl,b,?_⟩
  · intro p q nz
    by_contra n
    apply nz
    rw [f,Home263.outputField,Fork240.seed,onlyAtJ,if_neg n]
  · rw [b,Prod.mk.injEq]
    omega

open APFMark.Inside (twoModulators runWire prWire marksAt)

theorem postMarks (x : Room) :
    (ready x).2 = runWire twoModulators.dims
      (prWire twoModulators.dims (marksAt twoModulators Finset.univ)) x.2 := by
  have h : (written x).2 = x.2 := rfl
  exact congrArg (runWire twoModulators.dims
    (prWire twoModulators.dims (marksAt twoModulators Finset.univ))) h

theorem sameKept (m : Memory) :
    let y := ready (start m true false)
    let z := ready (start m false false)
    y.1.1 = z.1.1 ∧ y.2 = z.2 := by
  intro y z
  have mem (i : Bool) : (start m i false).2 = Pair083.named83 := rfl
  constructor
  · funext k
    exact Bool.eq_iff_iff.mpr ((Home263.onlyPair m true false k).trans
      (Home263.onlyPair m false false k).symm)
  · unfold y z
    rw [postMarks,postMarks,mem,mem]

/-- The control uses the same source, order, writer, probe and mark memory. -/
theorem allowed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := start m false false
    let y := ready x
    let j := y.1.2 site site
    let s := joined y
    let a := (s.1.2 (pos true) (pos true)).1
    let w := (cornerPath m i false).append hops
    InClass C gTwo x sameWord.val ∧
    history C hr (src m) (cornerPath m i false) y keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,cornerPath m i false⟩ ∧
    Executes step w (src m) s ∧ charge w = keys ∧
    InClass C gTwo (src m) ⟨Fork240.both,w⟩ ∧
    (∀ p q, y.1.2 p q ≠ zeroJ → p = site ∧ q = site) ∧
    (j.1.r,j.1.x) = (0,0) ∧ (j.2.y,j.2.z) = (0,0) ∧
    (a.r,a.x) ≠ (0,0) ∧ runs hit s ∧
    cls C (written x) ≠ (alignTwo C hr site).carrier ∧
    (InClass C gTwo (src m) ⟨gTwo,cornerTest m i false⟩ ↔ 4 ≤ cap C gTwo) := by
  intro x y j s a w
  obtain ⟨_,_,_,_,u,_,_,_,_,h,v,e,k,b,_,c,_,z,g⟩ := independent C hc hr m i false
  obtain ⟨p,q,r,_⟩ := coincidence m false
  exact ⟨u,h,v,e,k,b,p,q,r,fun l => Bool.false_ne_true (z.mp l),g.mpr rfl,
    fun l => Bool.false_ne_true (c.mp l),by simp only [(offered C hc hr m i false).2,
      true_and]⟩

end Seeker.Order264
