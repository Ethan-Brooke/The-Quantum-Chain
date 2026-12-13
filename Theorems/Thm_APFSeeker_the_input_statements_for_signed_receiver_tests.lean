/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_input_statements_for_signed_receiver_tests
title: Input in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Input161.lean and its original source and build records.
statement: Complete seven-address prefix, from before original service to the aligned room after both makes, both rereads, and the final two clock ticks.
-/
import Definitions.Def_APFSeeker_TheInputForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Input161

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge)

open Seeker.Word160

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served context)

theorem values (flipped : Bool) :
    Rect616.vertical (table flipped) 2 0 0 = 1 ∧
    Rect616.vertical (table flipped) 4 (-4) 0 = if flipped then 3 else 1 := by
  obtain ⟨_,_,u,c,_,_,u',c'⟩ := Signed160.referenceValues 0 0
  cases flipped
  · exact ⟨u,u'⟩
  · exact ⟨c,c'⟩

theorem signedIff (flipped : Bool) :
    Rect616.vertical (table flipped) 2 0 0 = Rect616.vertical (table flipped) 4 (-4) 0 ↔
      flipped = false := by
  rw [(values flipped).1,(values flipped).2]
  cases flipped <;> decide

theorem first (flipped : Bool) : Rect616.vertical (table flipped) 2 0 0 ≠ 0 := by
  rw [(values flipped).1]
  decide

theorem second (flipped : Bool) : RouteField160.reading .across (table flipped) ≠ 0 := by
  change Rect616.vertical _ 4 (-4) 0 ≠ 0
  rw [(values flipped).2]
  cases flipped <;> decide

theorem openBefore (flipped : Bool) (k : Fin 2) :
    runsQO (make .across) (prewrite flipped k) := by
  let z := base flipped k
  have h := (Trial148.guard (pattern flipped) k).mpr (first flipped)
  have hp := RouteField160.opens .across (Receiver148.cut z) h
  exact (RouteField160.guarded .across (pattern flipped) _
    (RouteField160.sameLinks .across z) hp).mpr (second flipped)

theorem linksAt (flipped : Bool) (k : Fin 2) :
    (prewrite flipped k).1.2.1 = table flipped := by
  have same (s : StQ (context 14)) : (atSecond .across s).1.2.1 = s.1.2.1 := rfl
  exact (same _).trans (RouteField160.sameLinks .across (base flipped k))

/-- Complete seven-address prefix, from before original service to the aligned
room after both makes, both rereads, and the final two clock ticks. -/
theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (flipped b : Bool) (k : Fin 2) :
    let x := startRoom flipped b
    let y := room flipped k
    let w := full .across k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x (base flipped k) ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO w x y ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 7 ≤ cap C gTwo) ∧
    charge w = Ledger160.seven .across ∧ Return.satisfies C hr (y.1.1,y.2) ∧
    y.1.1.1 Receiver148.detectorKey = true ∧ y.1.1.1 (detectorKey .across) = true := by
  intro x y w
  obtain ⟨old,service,serviceAd,_,_,_,_,_,_,run,spent,_,ad,keep⟩ :=
    Trial160.named C hc hr b k .across (pattern flipped) (first flipped)
  have active := second flipped
  obtain ⟨task,left,right,_⟩ := keep active
  exact ⟨old,service,serviceAd,(run _).mpr ⟨active,rfl⟩,ad.trans (and_iff_right active),
    spent,task,left,right⟩

end Seeker.Input161
