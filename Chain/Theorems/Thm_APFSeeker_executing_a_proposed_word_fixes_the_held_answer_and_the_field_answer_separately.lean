/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_executing_a_proposed_word_fixes_the_held_answer_and_the_field_answer_separately
title: Any successful fixed offer must pass the actual positive mark and field guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Any successful fixed offer must pass the actual positive mark and field guards. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_timing_is_exactly_the_side_that_the_earlier_make_accepts

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

open Seeker.Start256 (splitAfter watchAt savedAtSource)
open Seeker.Timing247 (onset enter)

theorem toLaunch (m : Memory) (i : Bool) :
    Executes step (toStart m i) (src m) (start m i) := by
  rw [toStart,splitAfter (Write259.resetReached m i)]
  refine ⟨selected m i,⟨opens m i,rfl⟩,?_⟩
  rw [executes_append]
  exact ⟨backHome m i,FieldLap130.run true _,FieldLap130.run false _⟩

theorem choices (m : Memory) (b i j : Bool) (z : Room)
    (r : Executes step (attempt b i j) (src m) z) :
    savedBit m = b ∧ i = j := by
  let head := onset.append ((watch b).append (pause i))
  let pre := (head.append remaining).append Raw243.reset
  change Executes step (((pre.append (moveBack j)).append Coupling.trial).append (ask j))
    (src m) z at r
  obtain ⟨y,p,_⟩ := (executes_append step _ _ _ _).mp r
  obtain ⟨x,q,_⟩ := (executes_append step _ _ _ _).mp p
  have h : savedBit m = b := by
    obtain ⟨t,a,_⟩ := (executes_append step _ _ _ _).mp q
    obtain ⟨u,c,_⟩ := (executes_append step _ _ _ _).mp a
    obtain ⟨v,d,_⟩ := (executes_append step _ _ _ _).mp c
    unfold head at d
    rw [splitAfter (enter (src m)).1] at d
    obtain ⟨s,k,_⟩ := (executes_append step _ _ _ _).mp d
    exact (savedAtSource m).symm.trans ((watchAt _ _ _).mp k).1
  refine ⟨h,?_⟩
  have e : pre = toReset m i := by unfold pre head; rw [← h]; rfl
  rw [e,splitAfter (Write259.resetReached m i)] at q
  obtain ⟨_,a,_⟩ := q
  exact ((sideIff m i j).mp a.1).symm

end Seeker.Probe262
