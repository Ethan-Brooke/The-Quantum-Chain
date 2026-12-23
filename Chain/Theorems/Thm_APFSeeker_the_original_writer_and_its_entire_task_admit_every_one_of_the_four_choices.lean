/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_original_writer_and_its_entire_task_admit_every_one_of_the_four_choices
title: One original service precedes the three preparations and all four choices with the full three address bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: One original service precedes the three preparations and all four choices with the full three address bill. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_three_preparations_measure_both_independent_contrasts_for_each_last_wire

set_option autoImplicit false

namespace Seeker.Close318

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

theorem named318 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    paid C hr x serveThenSettle89 s ∧
    (∀ m n : Signs, ∃ (w : Local) (z : Room),
      paid C hr x w z ∧ z.1 = s.1 ∧ signAt z 0 = m ∧ signAt z 1 = n ∧
      Persistence307.paid C hr x (run w false true) (last z) ∧
      ∀ k, Persistence307.paid C hr x (history k w) (finishAt k z)) ∧
    ∃ a b c : Local, atJoint C hr x s seedJ a ∧ atJoint C hr x s bothJ b ∧
      atJoint C hr x s otherJ c ∧
      ∀ k, closesAt C hr x (history k a) ∧ closesAt C hr x (history k b) ∧
        closesAt C hr x (history k c) ∧
        (future C x (history k a) (history k b) ↔ k true = false) ∧
        (future C x (history k a) (history k c) ↔ k false = false) := by
  intro x s
  obtain ⟨owner,mem,eq,ad,e,writ,cl,keeper,task,sweep,free,p⟩ := launch C hc hr b
  refine ⟨owner,mem,eq,ad,e,writ,cl,keeper,task,sweep,free,p,?_,?_⟩
  · intro m n
    obtain ⟨w,z,t,g,i,j,_⟩ := sixteen p m n
    exact ⟨w,z,t,g,i,j,(experiment t).1,fun k => post k t⟩
  · obtain ⟨u,v,w,l,r,t⟩ := three p
    exact ⟨u,v,w,l,r,t,fun k => ⟨complete l k,complete r k,complete t k,cuts l r t k⟩⟩

end Seeker.Close318
