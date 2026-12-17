/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_the_same_eight_ticks_without_the_feedback_serve_but_have_a_different_paid_reading
title: Removing just the feedback still serves and changes an actual paid reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: Removing just the feedback still serves and changes an actual paid reading. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_uses_the_relay_at_three_keys

set_option autoImplicit false

namespace Seeker.Drive197

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Cells151 (residual bit readCell)
open Seeker.Relay196 (recoverWord)

theorem noChange (s : Room) (k : Fin 2) (p : Fin 4) (h : Prepare150.atPhase k s p) :
    Prepare150.atPhase k (advance k s) p := by
  have e : (!(input p == false)) = input p := by cases input p <;> rfl
  exact stepAt s k p false (h.trans (congrArg (fun u => (u,eight p)) e.symm))

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem bypassServes (h : served C hr b w s a) :
    served C hr b (w.append bypass) (bypassRoom s) (a.1,a.2+1) := by
  have r := (Relay196.restorePaid h (Relay196.presentPaid h).2).1
  have f := advancePaid r.1 r.2.1 0
  have t := advancePaid f (by rw [sameListed]; exact r.2.1) 1
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Word.append_assoc,bypass,bypassRoom] using t
  · rw [bypassRoom,sameListed,sameListed]
    exact r.2.1
  · unfold Prepare150.atPhase bypassRoom
    rw [untouched 1 0 (by decide)]
    exact noChange _ _ _ r.2.2.1
  · apply noChange
    unfold Prepare150.atPhase
    rw [untouched 0 1 (by decide)]
    exact r.2.2.2

theorem actualDrive (h : paired s a) (k : Fin 2) : bit s (contact k) = drive a k := by
  fin_cases k
  · exact congrArg Prod.fst h.1
  · exact congrArg Prod.fst h.2

theorem oneChanged (a : Pair) :
    ∃ k : Fin 2, drive (cycle a) k ≠ drive (a.1,a.2+1) k := by
  obtain ⟨p,q⟩ := a
  fin_cases p <;> fin_cases q <;> decide +kernel

theorem paidRead (h : served C hr b w s a) (k : Fin 2) :
    answer C hr b w s k (drive a k) := by
  rw [← actualDrive h.2.2]
  exact Cells151.completeRead C hr b w s h.1 (contact k)

theorem sameBase (t : Room) :
    (response t).1 = (advance 1 (advance 0 (reopened t))).1 := by
  rw [(responseData t).1]
  rfl

theorem control (h : served C hr b w s a) :
    served C hr b (w.append lap) (endRoom s) (cycle a) ∧
    served C hr b (w.append bypass) (bypassRoom s) (a.1,a.2+1) ∧
    (endRoom s).1 = (bypassRoom s).1 ∧
    residual C (endRoom s) ≠ residual C (bypassRoom s) ∧
    ∃ k : Fin 2, ∃ d : Bool,
      answer C hr b (w.append lap) (endRoom s) k d ∧
      answer C hr b (w.append bypass) (bypassRoom s) k (!d) := by
  have f := law h
  have y := bypassServes h
  obtain ⟨k,ne⟩ := oneChanged a
  have opp : (!(drive (cycle a) k)) = drive (a.1,a.2+1) k :=
    (show ∀ u v : Bool, u ≠ v → (!u) = v by decide) _ _ ne
  refine ⟨f,y,sameBase (bank s),?_,k,drive (cycle a) k,paidRead f k,?_⟩
  · exact fun eq => ne (congrArg (fun x => drive x k) (Frame194.recover f y eq))
  · exact (congrArg (answer C hr b (w.append bypass) (bypassRoom s) k) opp).mpr (paidRead y k)

end Seeker.Drive197
