/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_every_successful_prefix_preserving_the_incoming_grid_and_book_leaves_both_clocks
title: Any in-budget prefix can alter the marks freely while the grid and book stay fixed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: Any in-budget prefix can alter the marks freely while the grid and book stay fixed. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_serving_trial_runs_after_either_feedback_cut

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

/-- A successful prefix from the actual source can leave arbitrary new mark interiors.
Only the incoming grid and book are required to be the same at the clock boundary. -/
theorem freeClock (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (w : W) (t : Room) (run : Executes step w (src m) t)
    (grid : t.1 = (src m).1) (paid : charge w ⊆ keys) (i : Bool) :
    let u := (((w.append (pause i)).append reset).append (FieldLap130.lap false)).append Coupling.trial
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (focused m i) ∧
    InClass C gTwo (src m) ⟨gTwo,u⟩ ∧
    history C hr (src m) u (ready (focused m i)) keys 3 := by
  let v := ((w.append (pause i)).append reset).append (FieldLap130.lap false)
  have eq : ((atTime i t).1,named83) = cleared m i :=
    congrArg (fun g => (g,named83)) (Gate258.sameTime t (src m) grid i)
  have r : Executes step reset (atTime i t) (cleared m i) := eq ▸ (resetRun _).1
  have e : Executes step v (src m) (focused m i) := by
    rw [show v = ((w.append (pause i)).append reset).append (FieldLap130.lap false) from rfl,
      executes_append]
    refine ⟨cleared m i,?_,FieldLap130.run false _⟩
    rw [executes_append]
    exact ⟨atTime i t,(executes_append step _ _ _ _).mpr ⟨t,run,(clocks t i).2.1⟩,r⟩
  have k : charge v ⊆ keys := by
    dsimp only [v]
    rw [charge_append,charge_append,charge_append,(clocks t i).1,FieldLap130.cost,
      Finset.union_empty,Finset.union_empty]
    exact Finset.union_subset paid (resetRun t).2
  exact closeRun C hc hr m i v e k

end Seeker.Feed260
