/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_new_record_separates_arrivals_but_the_finished_room_cannot_recover_the_agreement
title: The paid tests separate arrival times while identical finishes can still hide opposite agreement answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The paid tests separate arrival times while identical finishes can still hide opposite agreement answers. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_two_positive_tests_can_be_paired_to_accept_either_agreement_or_disagreement
import Theorems.Thm_APFSeeker_the_four_address_bound_is_attained_before_the_first_original_pair_write
import Theorems.Thm_APFSeeker_the_extra_way_record_remembers_the_arrival_after_the_original_keeper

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

open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Gate258 (agrees arrive)

theorem separation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (h : 4 ≤ cap C gTwo) (i : Bool) :
    let run := fun j => InClass C gTwo (src m) ⟨gTwo,(checked m j).append (ask i)⟩
    run i ∧ ¬ run (!i) ∧ ready (start m i) ≠ ready (start m (!i)) := by
  intro run
  have a := remembers C hc hr m i i
  have b := remembers C hc hr m (!i) i
  have neq : i ≠ (!i) := by cases i <;> decide
  refine ⟨a.2.2.mpr ⟨rfl,h⟩,fun q => neq (b.2.2.mp q).1,?_⟩
  intro eq
  have t := a.1.mpr rfl
  rw [eq] at t
  exact neq (b.1.mp t)

theorem sameCut (d e f : D) (i : Bool) :
    start (canonical97 d e) i = start (canonical97 d f) i := by
  unfold start backHome selected
  rw [Write259.lost d e f i]

theorem flips (d : D) (i : Bool) :
    agrees (arrive (canonical97 d d) i) ↔ ¬ agrees (arrive (canonical97 d (rev d)) i) := by
  have t (e : D) : savedBit (canonical97 d e) = (d.1 == e.1) := Timing247.canonicalTag _ _ _
  rw [Gate258.matchIff,Gate258.matchIff,t,t]
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> cases i <;> decide

theorem noAgreement (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (h : 4 ≤ cap C gTwo)
    (d : D) (i : Bool) (P : Room → Prop) :
    ¬ ∀ e : D, let m := canonical97 d e
      InClass C gTwo (src m) ⟨gTwo,checked m i⟩ →
      (P (ready (start m i)) ↔ agrees (arrive m i)) := by
  intro claim
  have ok (m : Memory) : InClass C gTwo (src m) ⟨gTwo,checked m i⟩ :=
    (receipt C hc hr m i).2.2.2.2.2.2.1.mpr h
  have a := claim d (ok _)
  have b := claim (rev d) (ok _)
  rw [sameCut d d (rev d) i,flips] at a
  have f := b.symm.trans a
  exact (fun x => f.mp x x) (f.mpr (fun x => f.mp x x))

end Seeker.Probe262
