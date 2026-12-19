/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_a_successful_read_of_the_partner_drive_is_not_itself_a_carried_distinction
title: An executed positive use can test a drive outside the protected family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: An executed positive use can test a drive outside the protected family. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ARecordOfMotionAndTheActualReturnOfTheSecondRing

set_option autoImplicit false

namespace Seeker.Raw289

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem outsideDelta (h : served C hr b w s (p,q)) (e : input q = true) :
    ¬ APFOne.Delta gTwo (fun z => (context89 z.2 1).1) := by
  intro f
  have ex : Executes step (contactW none) s (connect none s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have k := APFOne.a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
    gTwo (contactW none) s (connect none s) (noCharge none) ex
    (fun z => (context89 z.2 1).1) f
  change (context89 (connect none s).2 1).1 = (context89 s.2 1).1 at k
  rw [contactSign none s (h.2.1 1),h.2.2.2] at k
  exact Bool.false_ne_true (k.trans e)

theorem closeRun (h : served C hr b w s (p,q)) :
    served C hr b (w.append closeW) (closeAt s) (p,q+1+1+1) := by
  rw [closeW,← Word.append_assoc,← Word.append_assoc]
  exact secondPaid (secondPaid (secondPaid h))

theorem turnsBack (q : Fin 4) (lo : input q = false) :
    input (target true q) = true ∧ target true q + 1 + 1 + 1 = q := by
  revert lo q
  decide +kernel

theorem oneLoop (h : served C hr b w s (p,q)) :
    served C hr b (w.append (history true loop4)) (doneAt true loop4 s)
      (p,target true q) := by
  have k := Raw288.run true loop4 h
  have f : ∀ i j, positions true loop4 (i,j) = (i,target true j) := by decide +kernel
  rw [f] at k
  exact k

theorem loopRead (h : served C hr b w s (p,q)) :
    served C hr b ((w.append (history true loop4)).append positive)
      (doneAt true loop4 s) (p,target true q) := by
  have k := oneLoop h
  exact ⟨(feedbackRead k).2.1 (partnerFinish true q).2.1,k.2⟩

end Seeker.Raw289
