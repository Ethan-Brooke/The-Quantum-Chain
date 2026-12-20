/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_a_self_inverse_hold_breaks_twin_pairing_on_two_serial_presentations_at_the_original_three_keys
title: The original paid receiver separates two equal family numbers under a physical hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: Exact serial pass 220. The same wire acts on the two presented members and on all original B01 classes. An additional application restores the last presented profile. The probe is a separate continuation. No simultaneous storage or joint-only scope is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_switch_on_the_first_ring_is_its_own_physical_reverse_and_splits_one_family_number

set_option autoImplicit false

namespace Seeker.Physical305
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


open APFOccupant.AnyRings
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

/-- On first-ring signs 00 the two orders give 11 and 10. -/
theorem brokenTwin :
    Fiber220.swap (oppN (0,false,false)) = (0,true,true) ∧
    oppN (Fiber220.swap (0,false,false)) = (0,true,false) ∧
    ¬ (∀ v, Fiber220.swap (oppN v) = oppN (Fiber220.swap v)) := by
  refine ⟨rfl,rfl,fun h => ?_⟩
  have e := congrArg (fun v : WayN 2 => v.2.2) (h (0,false,false))
  exact (by decide : true ≠ false) e

theorem serial305 (C : NNReal) (hc : 1 ≤ C) :
    ∃ hr : Respects C,
    holdsOnOriginal hr Fiber220.pulse ∧
    reversesOnOriginal C Fiber220.pulse Fiber220.pulse ∧
    charge Fiber220.pulse = ∅ ∧
    (∀ x y : Room, project C (push Fiber220.switch x) = project C (push Fiber220.switch y) ↔
      project C x = project C y) ∧
    (¬ ∀ v, Fiber220.swap (oppN v) = oppN (Fiber220.swap v)) ∧
    (∀ a j i, held (context89 (Fiber220.mem a j) i) ∧
      held (context89 (Fiber220.change (Fiber220.mem a j)) i)) ∧
    (∀ a, tallyN (Fiber220.outPair a) = Fiber220.action (tallyN (Fiber220.pair a))) ∧
    numN (tallyN (Fiber220.pair true)) = numN (tallyN (Fiber220.pair false)) ∧
    numN (tallyN (Fiber220.outPair true)) ≠ numN (tallyN (Fiber220.outPair false)) ∧
    ∀ b, let x := launch b
         let s := flatFinish named83
         (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
         sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
         sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
         Executes step Coupling.trial x s ∧
         step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
         cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
         Executes step (pKeepTwo site).val.2 (flatWrite named83) s ∧
         satisfies C hr s ∧ charge Coupling.trial = keys ∧
         (∀ a, let p := Fiber220.path a
               let z := Fiber220.cut a true s
               Executes step (Fiber220.segment a false) s (Fiber220.cut a false s) ∧
               Executes step (Fiber220.segment a true) (Fiber220.cut a false s) z ∧
               (∀ j, satisfies C hr (s.1,Fiber220.mem a j) ∧
                 satisfies C hr (Fiber220.cut a j s)) ∧
               Complete C hr b p z ∧
               Complete C hr b (p.append Fiber220.pulse) (push Fiber220.switch z) ∧
               project C (push Fiber220.switch z) = project C (g := gTwo) (s.1,Fiber220.mem a true) ∧
               (InClass C gTwo x ⟨gTwo,p.append Fiber220.test⟩ ↔ a = true) ∧
               (InClass C gTwo x ⟨gTwo,p.append Fiber220.test⟩ ↔
                 0 < APFOriented.omult oppN (tallyN (Fiber220.outPair a)) (0,false,true))) ∧
         ∃ z, Complete C hr b ((Fiber220.path true).append Fiber220.test) z := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨hold,inv,faithful,_⟩ := pulseHold hr
  refine ⟨hr,hold,inv,Fiber220.free,faithful,brokenTwin.2.2,Fiber220.settled,
    Fiber220.familyAction,Fiber220.obstruction.1,Fiber220.obstruction.2,?_⟩
  intro b x s
  obtain ⟨owner,member,word,ad,serve,write,carrier,keep,met,price,_,casesA,final⟩ :=
    Fiber220.named C hc hr b
  refine ⟨owner,member,word,ad,serve,write,carrier,keep,met,price,?_,?_⟩
  · intro a p z
    obtain ⟨left,right,tasks,run,ok,cost,_,bill,probe,future⟩ := casesA a
    have done : Complete C hr b p z := ⟨run,ok,(tasks true).2,cost,bill,future⟩
    have lit : litAt z := by
      intro i
      change value ((Fiber220.change (Fiber220.mem a true)).1 i) = true
      rw [Fiber220.listed]
      rfl
    have restoredLast : project C (push Fiber220.switch z) =
        project C (g := gTwo) (s.1,Fiber220.mem a true) :=
      sameObject.mpr (agree_gives_same_profile C _ _ (pulseTwice (s.1,Fiber220.mem a true)))
    exact ⟨left,right,tasks,done,paidWire (u := Fiber220.switch) done lit
      Fiber220.free ⟨rfl,Fiber220.listed z.2⟩,restoredLast,probe,Fiber220.paidObservation C hc hr b a⟩
  · obtain ⟨z,run,ok,task,bill,future⟩ := final
    exact ⟨z,run,ok,task,Fiber220.checkedCost true,bill,future⟩

end Seeker.Physical305
