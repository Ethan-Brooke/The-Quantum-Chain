/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_both_fixed_feedback_paths_leave_the_prewrite_grid_and_book_intact
title: The native bank display and both four-update responses leave the grid intact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The native bank display and both four-update responses leave the grid intact. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_taps_are_reached_by_fixed_words_before_reset

set_option autoImplicit false

namespace Seeker.Feed260

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)
open Seeker.Write259 (cleared focused)
open Seeker.Relay196 (bank present)
open Seeker.Drive197 (endRoom)
open Seeker.Knock132 (after)
open Seeker.Timing247 (aim)
open Seeker.Raw243 (native headings)
open Seeker.Domain089 (context89)
open Seeker.Frame194 (paired reading)
open Seeker.RingTest (readD)
open Seeker.Relay196 (members reopened)
open Seeker.Drive197 (lit loaded toggle)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (famSum)
open APFMark.Inside (signZ drawCell)
open LawsOfForm (value)

theorem display (s : Room) : paidRun present s (bank s) := by
  refine ⟨Relay196.presentRuns s,?_,Drive197.bankGrid s⟩
  rw [Relay196.present,Relay196.storeWord,charge_append,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Knock132.nativeCost 1) (Relay196.sendCost _))
    (Relay196.sendCost _)) (Relay196.sendCost _)

theorem loopAt (s : Room) : paidRun Drive197.lap s (endRoom s) := by
  refine combine (display s)
    (show paidRun Drive197.respond (bank s) (endRoom s) from
      ⟨Drive197.runResponse _,?_,(Drive197.responseData _).1⟩)
  rw [Drive197.respond,charge_append,charge_append,Drive197.fourCharge,Drive197.fourCharge,
    Finset.union_empty,Finset.union_empty]
  exact Drive197.loadCost

theorem feedbackRun (s : Room) (late i : Bool) :
    let t := probe late (atTime i s)
    Executes step (feedback late i) s (endRoom t) ∧
    charge (feedback late i) ⊆ keys ∧ (endRoom t).1 = (atTime i s).1 := by
  intro t
  obtain ⟨e,k,g⟩ := approachRun s late i
  obtain ⟨u,v,y⟩ := loopAt t
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,e,u⟩,?_,y.trans g⟩
  rw [feedback,charge_append]
  exact Finset.union_subset k v

theorem sameField {g : Ctx} (w : Word Fr gTwo g)
    (d e f : D) (late i : Bool) {x y : St g}
    (p : Executes step w (endRoom (probe late (atTime i (src (canonical97 d e))))) x)
    (q : Executes step w (endRoom (probe late (atTime i (src (canonical97 d f))))) y) :
    x.1 = y.1 := by
  have a := Gate258.sameTime _ _ (Gate258.inputGrid _ _ (oneHeading d e f)) i
  exact WordGrid138.sameGrid w
    ((feedbackRun _ late i).2.2.trans (a.trans (feedbackRun _ late i).2.2.symm)) p q

end Seeker.Feed260
