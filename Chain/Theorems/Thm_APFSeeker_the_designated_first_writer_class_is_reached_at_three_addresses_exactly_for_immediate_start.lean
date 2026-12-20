/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_designated_first_writer_class_is_reached_at_three_addresses_exactly_for_immediate_start
title: The carrier criterion distinguishes timings with fresh or reused key and unchanged service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The carrier criterion distinguishes timings with fresh or reused key and unchanged service. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_early_home_make_and_its_omission_leave_the_identical_original_write_and_finish

set_option autoImplicit false

namespace Seeker.Home263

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

open Seeker.Source241 (initial opposed)
open Seeker.Write259 (key)

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i use : Bool) :
    let x := start m i use
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) :=
  Source241.fullRun C hc hr _ (stamp m i use).1

theorem carrierIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i use : Bool) :
    cls C (written (start m i use)) = (alignTwo C hr site).carrier ↔ i = true := by
  let j := home m i
  rw [(stamp m i use).2]
  have nz := (entries m i).1
  have h := (Source241.opens (initial j) j rfl).mpr (fun w => nz (Prod.ext w.1 w.2.1))
  obtain ⟨a,b,c⟩ := Source241.fullRun C hc hr _ h
  constructor
  · intro eq
    have d := (Source241.iffTarget C hc hr j).mp ⟨a,b,c,eq⟩
    exact (entries m i).2.mp d.1
  · intro t
    exact ((Source241.iffTarget C hc hr j).mpr ⟨(entries m i).2.mpr t,nz⟩).2.2.2

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i use : Bool) :
    let x := start m i use
    let y := ready x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toStart m i use) (src m) x ∧ InClass C gTwo x sameWord.val ∧
    history C hr x Coupling.trial y keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (six x).1.1 key = use ∧ (written x).1.1 key = true ∧
    history C hr (src m) (route m i use) y keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,route m i use⟩ ∧
    (cls C (written x) = (alignTwo C hr site).carrier ↔ i = true) := by
  intro x y
  have o := Arrival255.original C hc hr m i
  obtain ⟨a,b,c⟩ := service C hc hr m i use
  have r : Executes step (route m i use) (src m) y :=
    (executes_append step _ _ _ _).mpr ⟨_,toLaunch m i use,b.1⟩
  have k := (bill C hc hr m i use).1
  have cost := Relative225.price C _ _ _ r _ k 3 Fork240.basic
  exact ⟨o.1,o.2.1,o.2.2.1,toLaunch m i use,a,b,c,(initialBit m i use).1,
    (initialBit m i use).2,⟨r,b.2.1,k,cost⟩,cost.2.1.mpr (Fork240.capacity C hc),
    carrierIff C hc hr m i use⟩

end Seeker.Home263
