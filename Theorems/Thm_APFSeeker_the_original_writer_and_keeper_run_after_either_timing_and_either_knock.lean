/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_original_writer_and_keeper_run_after_either_timing_and_either_knock
title: The original writer and keeper run after either timing and either knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: The original writer and keeper run after either timing and either knock. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_turn_moves_through_a_whole_execution_and_is_invisible_to_its_profile
import Definitions.Def_APFSeeker_ContactTurnAndTiming261
import Theorems.Thm_APFSeeker_the_actual_writer_and_keeper_transport_the_common_phase_in_both_directions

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

open Seeker.Start256 (pause atTime clocks)
open Seeker.Write259 (cleared)

theorem flight (m : Memory) (s : Room) (k : s.1 = (src m).1) (i : Bool) :
    Executes step (lastFlight i) s (focused m i) ∧ charge (lastFlight i) ⊆ keys := by
  have eq : ((atTime i s).1,Seeker.Pair083.named83) = cleared m i :=
    congrArg (fun g => (g,Seeker.Pair083.named83)) (Gate258.sameTime s (src m) k i)
  have r : Executes step Raw243.reset (atTime i s) (cleared m i) :=
    eq ▸ (Raw243.resetRun (atTime i s)).1
  constructor
  · rw [lastFlight,executes_append]
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(clocks s i).2.1,r⟩,FieldLap130.run false _⟩
  · rw [lastFlight,charge_append,charge_append,(clocks s i).1,FieldLap130.cost,
        Finset.empty_union,Finset.union_empty]
    exact (Raw243.resetRun s).2

theorem transport (m : Memory) (s : Room) (e : s.1 = (src m).1) (b i : Bool) :
    Executes step (lastFlight i) (afterChange b s) (launch m b i) ∧ charge (lastFlight i) ⊆ keys := by
  obtain ⟨p,c⟩ := flight m (afterChange false s) e i
  cases b
  · exact ⟨p,c⟩
  · exact ⟨move 1 _ p,c⟩

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (b i : Bool) : reaches C hr (launch m b i) := by
  have p := (Write259.reached C hc hr m i).1
  cases b
  · exact p
  · exact rotateLaunch C hc hr _ 1 p

theorem sameWriter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    written (launch m true i) = spin 1 (written (launch m false i)) ∧
    ready (launch m true i) = spin 1 (ready (launch m false i)) :=
  (writing (focused m i) 1 (Write259.reached C hc hr m i).1.2.2.1).2

end Seeker.Cross261
