/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_the_captured_cell_compares_the_incoming_sign_in_every_local_frame
title: The captured cell gives a frame independent comparison at the two reached cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: The captured cell gives a frame independent comparison at the two reached cuts. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_IncomingGate258

set_option autoImplicit false

namespace Seeker.Gate258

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

open APFPaper6.TurnRule3
open APFSib.Links (turnFirstAtEach turnSecondAtEach)

theorem frame (x : Room) (g h : V3 → ZMod 4) :
    agrees ((x.1.1,turnFirstAtEach g (turnSecondAtEach h x.1.2)),x.2) ↔ agrees x := by
  simp only [agrees,Frame257.frame]

theorem leadRun (m : Memory) (i : Bool) :
    Executes step (lead m i) (src m) (arrive m i) ∧
    charge (lead m i) = charge onset := by
  constructor
  · rw [lead,executes_append]
    refine ⟨captured (src m),(enter (src m)).1,?_⟩
    rw [executes_append]
    exact ⟨captured (src m),(onlyRead m (savedBit m)).mpr rfl,(clocks (captured (src m)) i).2.1⟩
  · rw [lead,charge_append,charge_append,watchCost,(clocks (src m) i).1,
      Finset.empty_union,Finset.union_empty]

theorem marks (m : Memory) (i : Bool) :
    (arrive m i).2 = (captured (src m)).2 := by
  cases i <;> rfl

theorem grid (m : Memory) (i : Bool) :
    (arrive m i).1 = (atTime i (src m)).1 := by
  have e := (enter (src m)).2.2.1
  cases i
  · exact gridOnly e
  · exact e

theorem incoming (m : Memory) (i : Bool) :
    blank (arrive m i) ∧ earlierSign (arrive m i).1.2 = i ∧
      LawsOfForm.value ((arrive m i).2.1 0) = savedBit m := by
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [grid]
    cases i <;> rfl
  · rw [grid]
    obtain ⟨_,_,a,b,_⟩ := twoSigns m
    cases i
    · exact b
    · exact a
  · rw [marks]
    exact (enter (src m)).2.2.2.2.2.1.trans (savedAtSource m)

theorem matchIff (m : Memory) (i : Bool) :
    agrees (arrive m i) ↔ savedBit m = i := by
  rw [agrees,(incoming m i).2.1,(incoming m i).2.2]


end Seeker.Gate258
