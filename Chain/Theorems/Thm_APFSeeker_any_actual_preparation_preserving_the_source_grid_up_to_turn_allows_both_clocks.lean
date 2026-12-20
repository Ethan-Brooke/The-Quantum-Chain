/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_any_actual_preparation_preserving_the_source_grid_up_to_turn_allows_both_clocks
title: Every successful preparation retaining the source grid up to a common turn allows both start times
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Every successful preparation retaining the source grid up to a common turn allows both start times. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_all_successful_three_key_preparations_can_exchange_their_two_native_paths
import Theorems.Thm_APFSeeker_the_original_writer_and_keeper_run_after_either_timing_and_either_knock

set_option autoImplicit false

namespace Seeker.Cross261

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
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem afterPrefix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (w : W) (s : Room) (n : ℕ)
    (run : Executes step w (src m) s) (paid : charge w ⊆ keys)
    (link : s.1 = (spin n (src m)).1) (i : Bool) :
    complete C hr (src m) (w.append (lastFlight i)) (spin n (focused m i)) := by
  let t : Room := ((src m).1,s.2)
  have e : s = spin n t := Prod.ext link rfl
  obtain ⟨p,k⟩ := flight m t rfl i
  have q := move n (lastFlight i) p
  rw [← e] at q
  have a := rotateLaunch C hc hr (focused m i) n (Write259.reached C hc hr m i).1
  apply finishRun C hc hr
  refine ⟨(executes_append step _ _ _ _).mpr ⟨s,run,q⟩,?_,a⟩
  rw [charge_append]
  exact Finset.union_subset paid k

theorem afterMarks (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (w : W) (s : Room)
    (run : Executes step w (src m) s) (paid : charge w ⊆ keys) :
    let t := spin (turns w) (mix (src m) s)
    Executes step (markPath gTwo.1 w) (src m) t ∧ t.2 = s.2 ∧
    ∀ i : Bool, complete C hr (src m) ((markPath gTwo.1 w).append (lastFlight i))
      (spin (turns w) (focused m i)) := by
  intro t
  have p : Executes step (markPath gTwo.1 w) (src m) t := marksGo gTwo.1 w run (src m).1
  exact ⟨p,rfl,afterPrefix C hc hr m (markPath gTwo.1 w) t (turns w) p
    (Finset.Subset.trans (markCost _ _) paid) rfl⟩

end Seeker.Cross261
