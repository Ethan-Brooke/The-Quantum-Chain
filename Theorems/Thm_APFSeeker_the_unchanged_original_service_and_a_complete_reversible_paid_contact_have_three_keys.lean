/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_unchanged_original_service_and_a_complete_reversible_paid_contact_have_three_keys
title: The original joint protocol, the full carried task and both directions use three original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The original joint protocol, the full carried task and both directions use three original keys. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_five_class_contact_and_its_inverse_preserve_the_whole_served_history

set_option autoImplicit false

namespace Seeker.Persistence307
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)

open Seeker.Families090 (cellTest90)
open Seeker.PhysicalCarry097
open Seeker.Row098 (memberLoss98 sector98 sectorLoss98)

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) :
    let s := start site e m
    let z := finish x y
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site e (packed97 x y)) sameWord.val ∧
    HeldEnd097.sourceFamily97 (HeldEnd097.history97 e x y) = testedAt97 x y ∧
    memberLoss98 (testedAt97 x y) ∧
    paid C hr s (Chain097.history97 x y) z ∧
    paid C hr s (path x y) (contact z) ∧
    paid C hr s ((path x y).append pulse) (contact (contact z)) ∧
    (∀ j : Fin 18, let r := (path x y).append (cellTest90 j)
      charge r = keys ∧ (∀ ε, bill86 ε r = 3*ε) ∧
      (InClass C gTwo s ⟨gTwo,r⟩ ↔ value ((change (packed97 x y)).2 j) = true) ∧
      (value ((change (packed97 x y)).2 j) = true → ∃ q, paid C hr s r q)) := by
  dsimp only
  have beginRun := serviceAtRepresentative C hc hr e m x y
  dsimp only at beginRun
  rw [reachedRepresentative] at beginRun
  obtain ⟨joint,mem,ok,run,_,task,price,_⟩ := beginRun
  have pre := budget hc hr run task price
  have post : paid C hr (start site e m) (path x y) (contact (finish x y)) := extend hc pre
  have sect : sector98 (testedAt97 x y) := ⟨(x,y),List.Perm.refl _⟩
  refine ⟨joint,mem,ok,Ground098.sourceAt98 e x y,sectorLoss98 _ sect,pre,post,extend hc post,?_⟩
  intro j
  rw [form] at post
  obtain ⟨cost,bill,test,ran⟩ := Service097.checked97 C hc hr _ _ (path x y) j post.1
    post.2.2.2.1 post.2.2.1
  refine ⟨cost,bill,test,?_⟩
  intro h
  obtain ⟨q,r,t⟩ := ran h
  exact ⟨q,budget hc hr r t cost⟩

end Seeker.Persistence307
