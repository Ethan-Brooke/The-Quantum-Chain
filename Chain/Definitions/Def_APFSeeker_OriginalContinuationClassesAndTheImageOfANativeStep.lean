/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_OriginalContinuationClassesAndTheImageOfANativeStep
title: The original receiver on its physical classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: The class is B01 with the original Cont. Each step has raw witnesses. No inverse or compatibility of successive witnesses is stipulated.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_restores_every_paid_future_while_the_context_hold_test_fails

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


abbrev State (C : NNReal) (g : Ctx) :=
  APFOccupant.OnTheOriginal.Obj step resource calibration (cap C) g

def project (C : NNReal) {g : Ctx} (x : St g) : State C g :=
  APFB01.physicalClass (InClass C g) x

/-- Test membership using exactly the original continuation predicate. -/
def accepts (C : NNReal) (g : Ctx) : State C g → WordFrom Fr g → Prop :=
  Quot.lift (InClass C g) (fun _ _ e => e)

/-- Image of the native fragment relation. A path made of images need
not lift automatically. The proofs below check the words actually used. -/
def imageStep (C : NNReal) (g h : Ctx) (f : Fr g h) (a : State C g) (b : State C h) : Prop :=
  ∃ x y, step g h f x y ∧ project C x = a ∧ project C y = b

def reading (hr : Respects C) (d : APFOne.Dist gTwo) : State C gTwo → Bool :=
  APFB06.onPhysical (InClass C gTwo) d.val (hr gTwo d)

def keeps (g : Ctx) (w : WordFrom Fr g) (j : Rec g) : Prop := j ∈ resource g w

/-- Identity on every listed reading. The unrecorded state may move. -/
def holdsOnOriginal (hr : Respects C) (w : LocalWord) : Prop :=
  ∀ {ι : Type} (list : ι → APFOne.Dist gTwo) (G : ι → ι → ℝ),
    IsHoldWord (Record := Rec) (Raw := State C) (accepts C) keeps (imageStep C)
      w (reading hr) list G (Equiv.refl ι) (fun _ => false)

def reversesOnOriginal (C : NNReal) (w v : LocalWord) : Prop :=
  IsAdmittedReverse (Record := Rec) (Raw := State C) (accepts C) keeps (imageStep C) w v

end Seeker.Physical305
