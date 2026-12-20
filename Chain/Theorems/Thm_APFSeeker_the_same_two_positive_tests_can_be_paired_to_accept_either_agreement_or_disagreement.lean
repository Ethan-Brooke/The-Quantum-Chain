/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_same_two_positive_tests_can_be_paired_to_accept_either_agreement_or_disagreement
title: Exact admission of the two tests separates a recorded timing from a chosen timing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Exact admission of the two tests separates a recorded timing from a chosen timing. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_serving_member_runs_after_the_earlier_probe_and_the_receiver_rereads_its_result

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

theorem attemptIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (b i j : Bool) :
    InClass C gTwo (src m) ⟨gTwo,attempt b i j⟩ ↔
      savedBit m = b ∧ i = j ∧ 4 ≤ cap C gTwo := by
  have price : InClass C gTwo (src m) ⟨gTwo,checked m i⟩ ↔ 4 ≤ cap C gTwo :=
    (receipt C hc hr m i).2.2.2.2.2.2.1
  constructor
  · intro a
    obtain ⟨t,r⟩ := a.1
    obtain ⟨x,y⟩ := choices m b i j t r
    subst b j
    exact ⟨rfl,rfl,price.mp a⟩
  · rintro ⟨rfl,rfl,bound⟩
    exact price.mpr bound

theorem bothMenus (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    (InClass C gTwo (src m) ⟨gTwo,attempt i i i⟩ ↔
      Gate258.agrees (Gate258.arrive m i) ∧ 4 ≤ cap C gTwo) ∧
    (InClass C gTwo (src m) ⟨gTwo,attempt (!i) i i⟩ ↔
      ¬ Gate258.agrees (Gate258.arrive m i) ∧ 4 ≤ cap C gTwo) := by
  rw [attemptIff C hc hr,attemptIff C hc hr,Gate258.matchIff]
  have e : savedBit m = (!i) ↔ savedBit m ≠ i :=
    (show ∀ a b : Bool, a = (!b) ↔ a ≠ b by decide) _ _
  simp only [e,true_and]

theorem bothServed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (b i j : Bool) (a : InClass C gTwo (src m) ⟨gTwo,attempt b i j⟩) :
    history C hr (src m) (attempt b i j) (ready (start m i)) (spent i) 4 := by
  obtain ⟨x,y,_⟩ := (attemptIff C hc hr m b i j).mp a
  subst b j
  exact (receipt C hc hr m i).2.2

end Seeker.Probe262
