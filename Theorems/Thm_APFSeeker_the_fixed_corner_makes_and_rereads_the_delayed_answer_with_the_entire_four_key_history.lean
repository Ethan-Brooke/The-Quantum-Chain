/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_fixed_corner_makes_and_rereads_the_delayed_answer_with_the_entire_four_key_history
title: Only the delayed route completes the same shifted make and reread with all four addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Only the delayed route completes the same shifted make and reread with all four addresses. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_designated_first_writer_class_is_reached_at_three_addresses_exactly_for_immediate_start
import Theorems.Thm_APFSeeker_the_same_shifted_reader_after_service_opens_on_delay_and_on_delay_alone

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

open Seeker.Fork240 (joined hit probe readout launch endRoom extra fourKeys)
open Seeker.Write259 (key)

theorem readIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (i use : Bool) :
    ((∃ z, Executes step (testRoute m i use) (src m) z) ↔ i = false) ∧
    (InClass C gTwo (src m) ⟨gTwo,testRoute m i use⟩ ↔ i = false ∧ 4 ≤ cap C gTwo) := by
  have e : (∃ z, Executes step (testRoute m i use) (src m) z) ↔ i = false := by
    simp only [testRoute,Start256.splitAfter (toLaunch m i use)]
    exact (Fork240.admitsReadout (service C hc hr m i use).2.1.1).trans (assay m i use)
  refine ⟨e,?_⟩
  change ((∃ z, Executes step (testRoute m i use) (src m) z) ∧
    calibration gTwo (charge (testRoute m i use)) ≤ _) ↔ _
  rw [e,(bill C hc hr m i use).2,Fork240.probeCharge.2]

theorem readBack (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (use : Bool) :
    let y := ready (start m false use)
    let s := joined y
    let v := act hit s
    s.1.1 extra = false ∧
    Executes step probe s v ∧ v.1.1 extra = true ∧
    history C hr (src m) (testRoute m false use) (endRoom v) fourKeys 4 := by
  intro y s v
  have r := (service C hc hr m false use).2.1
  have h : runs hit s := (assay m false use).mpr rfl
  have b : Executes step probe s v :=
    ⟨_,⟨h,rfl⟩,_,⟨Fork240.echoOn _,rfl⟩,rfl⟩
  have e : Executes step (testRoute m false use) (src m) (endRoom v) := by
    rw [testRoute,Start256.splitAfter (toLaunch m false use),readout,executes_append]
    exact ⟨v,(executes_append step _ _ _ _).mpr
      ⟨s,Fork240.launchRun r.1,b⟩,(Fork240.finish v).1⟩
  have t := (bill C hc hr m false use).2
  have p : (endRoom v).1.1 key = y.1.1 key := by
    change Function.update y.1.1 extra true key = _
    exact Function.update_of_ne (show key ≠ extra by decide) ..
  have blank : s.1.1 extra = false := by
    apply Bool.eq_false_iff.mpr
    exact fun u => (show extra ≠ key by decide) ((onlyPair m false use extra).mp u)
  exact ⟨blank,b,Fork240.echoOn _,⟨e,Fork240.keptTask C hr y _ r.2.1 p rfl,t,
    Relative225.price C _ _ _ e _ t 4 Fork240.probeCharge.2⟩⟩

end Seeker.Home263
