/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_two_orders_meet_before_the_second_knock_with_the_first_mark_still_present
title: The same stored sign meets opposite arriving signs before the same knock and the rooms immediately rejoin
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: The same stored sign meets opposite arriving signs before the same knock and the rooms immediately rejoin. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneKnockAcrossOneFlightAtTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

theorem movePast (s : Room) :
    Executes step delay (after 0 s) (after 0 (later s)) := by
  have eq : later (after 0 s) = after 0 (later s) := by
    apply Prod.ext
    · exact Start256.gridOnly (x := after 0 s) (y := s) rfl
    · rfl
  exact (congrArg (Executes step delay (after 0 s)) eq).mp (FieldLap130.run true _)

theorem tags (s : Room) : (after 0 s).2.1 = s.2.1 := by
  funext j
  fin_cases j <;> rfl

theorem atKnock (m : Memory) (i : Bool) :
    Executes step (lead m i) (src m) (arrive m i) ∧
    LawsOfForm.value ((arrive m i).2.1 0) = savedBit m ∧
    Origin248.earlierSign (arrive m i).1.2 = i ∧
    (agrees (arrive m i) ↔ savedBit m = i) ∧
    Executes step (nativeWord 0) (arrive m i) (after 0 (arrive m i)) ∧
    Executes step (pause (!i)) (after 0 (arrive m i)) (meet m) := by
  have h := Gate258.incoming m i
  refine ⟨(Gate258.leadRun m i).1,h.2.2,h.2.1,Gate258.matchIff m i,
    Knock132.nativeRuns 0 _,?_⟩
  cases i
  · exact (Start256.clocks (meet m) true).2.1
  · exact movePast (captured (src m))

theorem merge (m : Memory) (i : Bool) :
    Executes step (cross m i) (src m) (meet m) ∧
    charge (cross m i) = charge onset ∪ charge (nativeWord 0) := by
  obtain ⟨go,_,_,_,p,q⟩ := atKnock m i
  constructor
  · rw [cross,executes_append]
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,go,p⟩,q⟩
  · rw [cross,charge_append,charge_append,(Gate258.leadRun m i).2,
      (Start256.clocks (src m) (!i)).1,Finset.union_empty]

theorem firstContact (m : Memory) :
    LawsOfForm.value ((meet m).2.1 0) = savedBit m ∧
    (meet m).1 = (later (src m)).1 ∧
    (agrees (arrive m true) ↔ ¬ agrees (arrive m false)) := by
  have p : (meet m).2.1 = (arrive m false).2.1 := by
    exact tags (arrive m false)
  refine ⟨?_,Gate258.grid m false,?_⟩
  · rw [p]
    exact (Gate258.incoming m false).2.2
  · rw [Gate258.matchIff,Gate258.matchIff]
    cases savedBit m <;> decide

end Seeker.Order264
