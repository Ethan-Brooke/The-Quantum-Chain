/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_four_address_bound_is_attained_before_the_first_original_pair_write
title: The earlier probe attains the fourth address bound and leaves the pair entry fresh
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The earlier probe attains the fourth address bound and leaves the pair entry fresh. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_any_selective_test_before_a_fresh_writer_keeps_an_extra_grid_entry_forever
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

open Seeker.Gate258 (lead offered arrive)
open Seeker.Start256 (splitAfter)

theorem selective (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool)
    (h : 4 ≤ cap C gTwo) :
    let v := (remaining.append Raw243.reset).append (moveBack i)
    offered C m i v ∧ ¬ offered C m (!i) v ∧
    Executes step v (arrive m i) (start m i) ∧ (start m i).1.1 Write259.key = false := by
  intro v
  have eq (j : Bool) : (lead m j).append v = (toReset m j).append (moveBack i) := by
    simp only [v,toReset,Word.append_assoc]
  have run : Executes step ((lead m i).append v) (src m) (start m i) := by
    rw [eq]
    exact toLaunch m i
  have lim : calibration gTwo (charge (toStart m i)) ≤ cap C gTwo := by
    have p := (bill C hc hr m i).1
    rw [route,charge_append] at p
    have sub : charge (toStart m i) ⊆ spent i := p ▸
      (Finset.subset_union_left : charge (toStart m i) ⊆
        charge (toStart m i) ∪ charge Coupling.trial)
    have le : calibration gTwo (charge (toStart m i)) ≤ calibration gTwo (spent i) :=
      Nat.cast_le.mpr (Finset.card_le_card sub)
    rw [amount] at le
    exact le.trans h
  refine ⟨⟨⟨_,run⟩,?_⟩,?_,(splitAfter (Gate258.leadRun m i).1 v _).mp run,(freshPair m i).1⟩
  · change calibration gTwo (charge ((lead m i).append v)) ≤ cap C gTwo
    rw [eq]
    exact lim
  · intro bad
    obtain ⟨t,p⟩ := bad.1
    change Executes step ((lead m (!i)).append v) (src m) t at p
    rw [eq,splitAfter (Write259.resetReached m (!i))] at p
    obtain ⟨_,a,_⟩ := p
    exact (show ∀ b : Bool, b ≠ (!b) by decide) i ((sideIff m (!i) i).mp a.1)

theorem sharp (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool)
    (h : 4 ≤ cap C gTwo) :
    let v := (remaining.append Raw243.reset).append (moveBack i)
    offered C m i v ∧ ¬ offered C m (!i) v ∧
    (start m i).1.1 Write259.key = false ∧
    calibration gTwo (charge (route m i)) = 4 ∧
    InClass C gTwo (src m) ⟨gTwo,checked m i⟩ ∧
    cls C (written (start m i)) ≠ (alignTwo C hr site).carrier ∧
    cls C (ready (start m i)) ≠ (alignTwo C hr site).carrier := by
  intro v
  obtain ⟨a,b,p,f⟩ := selective C hc hr m i h
  obtain ⟨_,_,_,_,d⟩ := priceOfTiming C hc hr m i v a b p f
  have full := (receipt C hc hr m i).2.2
  have e := (service C hc hr m i).2.2
  have hit : Executes step (Coupling.motion.append Write259.make) (start m i) (written (start m i)) :=
    (executes_append step _ _ _ _).mpr ⟨_,Run128.sixRun _,_,e,rfl⟩
  exact ⟨a,b,f,by rw [(bill C hc hr m i).1,amount],full.2.2.2.2.1.mpr h,
    (d _ _ hit).2.1,(d _ _ (service C hc hr m i).2.1.1).2.1⟩

end Seeker.Probe262
