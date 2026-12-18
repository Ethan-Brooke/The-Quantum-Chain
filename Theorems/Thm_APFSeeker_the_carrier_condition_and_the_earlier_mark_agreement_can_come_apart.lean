/-
APF Foundation Ledger — private research, Seeker 263
name: APFSeeker_the_carrier_condition_and_the_earlier_mark_agreement_can_come_apart
title: The same carrier criterion chooses opposite agreement answers under a reversal of the second ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The same carrier criterion chooses opposite agreement answers under a reversal of the second ring. Supplied original world and source. Both schedules use the original pair address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_designated_first_writer_class_is_reached_at_three_addresses_exactly_for_immediate_start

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

open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Gate258 (arrive agrees)

theorem agreement (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (i use : Bool) (hit : cls C (written (start m i use)) = (alignTwo C hr site).carrier) :
    agrees (arrive m i) ↔ savedBit m = true := by
  rw [(carrierIff C hc hr m i use).mp hit,Gate258.matchIff]

theorem discard (d e f : D) (i use : Bool) :
    start (canonical97 d e) i use = start (canonical97 d f) i use := by
  unfold start aim
  rw [Write259.lost d e f i]

theorem splitSign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d : D) (use : Bool) :
    let a := canonical97 d d
    let b := canonical97 d (rev d)
    InClass C gTwo (src a) ⟨gTwo,route a true use⟩ ∧
    InClass C gTwo (src b) ⟨gTwo,route b true use⟩ ∧
    cls C (written (start a true use)) = (alignTwo C hr site).carrier ∧
    start a true use = start b true use ∧
    agrees (arrive a true) ∧ ¬ agrees (arrive b true) := by
  intro a b
  have ok (m : Memory) := (named C hc hr m true use).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨ok a,ok b,(carrierIff C hc hr a true use).mpr rfl,discard _ _ _ _ _,?_⟩
  have t (e : D) : savedBit (canonical97 d e) = (d.1 == e.1) :=
    Timing247.canonicalTag (Fork240.factors true true) d e
  dsimp only [a,b]
  rw [Gate258.matchIff,Gate258.matchIff,t,t]
  rcases d with ⟨p,q⟩
  cases p <;> cases q <;> decide

end Seeker.Home263
