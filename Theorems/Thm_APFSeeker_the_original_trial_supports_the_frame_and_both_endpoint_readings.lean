/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_the_original_trial_supports_the_frame_and_both_endpoint_readings
title: The frame and the two relay readings on the actual original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's Undoing.frame and relayBack, the original numOfTwo sign reading, Seeker 132 and 193. Original receiver only. No spatial field installation or inverse for a making.
status: Proved for the stated private research scope.
statement: The same held pair serves either original start. The first eight frames have distinct paid continuations, and the eighth step restores the paid profile. The relay comparisons are numerical.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_eight_reached_frames_have_different_paid_futures_on_the_same_grid

set_option autoImplicit false

namespace Seeker.Frame194

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (frame relayBack)
open APFSib.Links (iTurn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Revive192 (previous back)
open Seeker.Reflection193 (flipRoom flipWord)
open Seeker.Cells151 (residual)

open Seeker.Return (cls)

theorem originalPair (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool, HeldGrid138.OriginalRun C hr b 0 ∧
      served C hr b (startLeg 0 0) home a := by
  have start := (HeldGrid138.named C hc hr false 0).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,both,_⟩ := start
  obtain ⟨p,l⟩ := Prepare150.phaseExists 0 home (both 0)
  obtain ⟨q,r⟩ := Prepare150.phaseExists 1 home (both 1)
  exact ⟨(p,q),fun b => ⟨(HeldGrid138.named C hc hr b 0).1,
    beforeTests C hc hr b 0 0,drawn 0 0,l,r⟩⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool,
      let w := startLeg 0 0
      HeldGrid138.OriginalRun C hr b 0 ∧ served C hr b w home a ∧
      (∀ n : ℕ, served C hr b (runFrame w n) (mirror^[n] home) (spin^[n] a) ∧
        (mirror^[n] home).1 = home.1 ∧ (mirror^[n] home).2.1 = home.2.1 ∧
        reading (mirror^[n] home) = frame^[n] (reading home)) ∧
      joined C hr b (runFrame w 2) ((w.append (nativeWord 0)).append (nativeWord 1))
        (mirror (mirror home)) (after 1 (after 0 home)) ∧
      reading (mirror (mirror home)) = iTurn (reading home) ∧
      Function.Injective (fun i : Fin 8 => residual C (mirror^[i.val] home)) ∧
      Function.Injective (fun i : Fin 8 => cls C (mirror^[i.val] home)) ∧
      joined C hr b (runFrame w 8) w (mirror^[8] home) home ∧
      served C hr b (across w) (reversed home) (opposite a) ∧
      reading (reversed home) = reverseEnds (reading home) ∧
      reverseEnds (relay (reading (reversed home))) = relayBack (reading home) ∧
      reverseEnds (relayBack (reading (reversed home))) = relay (reading home) ∧
      joined C hr b (across (across w)) w (reversed (reversed home)) home := by
  obtain ⟨a,p⟩ := originalPair C hc hr
  refine ⟨a,?_⟩
  intro b
  obtain ⟨orig,h⟩ := p b
  have d := acrossPaid h
  have m := doubleFrame h
  exact ⟨orig,h,frameRun h,m.1,m.2,paidEight h,profileEight h,backAtEight h,
    d.1,d.2.1,d.2.2.1,d.2.2.2,undoEnds h⟩

end Seeker.Frame194
