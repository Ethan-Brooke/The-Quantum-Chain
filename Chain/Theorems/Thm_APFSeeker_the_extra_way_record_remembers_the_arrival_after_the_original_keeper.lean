/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_extra_way_record_remembers_the_arrival_after_the_original_keeper
title: A common later positive read separates the two admitted services at the exact four key budget
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: A common later positive read separates the two admitted services at the exact four key budget. Supplied original world and source. The earlier field test keeps its own address.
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

theorem addressIff (i j : Bool) : probeKey j ∈ spent i ↔ j = i := by
  rw [spent,Finset.mem_insert]
  simp only [newKey,or_false]
  cases i <;> cases j <;> decide

theorem remembers (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i j : Bool) :
    let y := ready (start m i)
    (y.1.1 (address j) = true ↔ j = i) ∧
    (∀ z, Executes step (ask j) y z ↔ j = i ∧ z = y) ∧
    (InClass C gTwo (src m) ⟨gTwo,(checked m i).append (ask j)⟩ ↔ j = i ∧ 4 ≤ cap C gTwo) := by
  intro y
  have f := (receipt C hc hr m i).2.2
  have bit : y.1.1 (address j) = true ↔ j = i := by
    rw [First224.bookLaw _ f.1,Gate258.emptyBook,f.2.2.1]
    exact (or_iff_right Bool.false_ne_true).trans (addressIff i j)
  refine ⟨bit,fun z => (read y z j).trans (and_congr_left' bit),?_⟩
  rw [f.2.2.2.2.2 (ask j)]
  constructor
  · rintro ⟨⟨z,r⟩,h⟩
    have e := bit.mp ((read y z j).mp r).1
    subst j
    have p : spent i ∪ charge (ask i) = spent i := by
      rw [(charges i).2]
      exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr ((addressIff i i).mpr rfl))
    rw [p,amount] at h
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    refine ⟨⟨y,(read y y _).mpr ⟨bit.mpr rfl,rfl⟩⟩,?_⟩
    rw [(charges _).2,Finset.union_eq_left.mpr
      (Finset.singleton_subset_iff.mpr ((addressIff _ _).mpr rfl)),amount]
    exact h

end Seeker.Probe262
