/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_balance_agrees_with_the_designated_class_on_the_two_arrivals_but_not_by_orientation_alone
title: The earlier raw reference and later retained data do not decide whether the incoming opposed weights balance
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The earlier raw reference and later retained data do not decide whether the incoming opposed weights balance. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_actual_arrivals_have_opposed_weights_one_to_one_and_nine_to_one
import Theorems.Thm_APFSeeker_the_complete_raw_reference_allows_both_projected_answers_from_one_past

set_option autoImplicit false

namespace Seeker.Balance268

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem noDecoder (m : Memory) :
    ¬ ∃ f : Room → (TiedGrid.Rc → Bool) → Memory → Prop,
      ∀ t, let v := incoming m t false
           f (start m true false) v.1.1 v.2 ↔ balanced (here v) := by
  rintro ⟨f,h⟩
  have k (t : Bool) : f (start m true false) (incoming m t false).1.1
      (incoming m t false).2 ↔ t = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := weightLaw m t
    exact (h t).trans e
  have a := (k true).mpr rfl
  rw [(Raw267.sameData m).1,(Raw267.sameData m).2] at a
  exact (show false ≠ true by decide) ((k false).mp a)

theorem unturnedLimit (m : Memory) (i : Bool) :
    let f := APFMark.Inside.firstOf (meet m).2
    Executes step (Order264.cross m i) (src m) (meet m) ∧
    Reference252.partnerOf f = APFMark.Inside.secondOf (meet m).2 ∧
    Reference252.unturned f = reference m ∧ current f = J (Reference252.unturned f) ∧
    ¬ ∃ p : D → Prop, ∀ t, p (Reference252.unturned f) ↔ balanced (here (start m t false)) := by
  obtain ⟨a,b,c,d,_⟩ := Raw267.common m i
  refine ⟨a,b,c,d,?_⟩
  rintro ⟨p,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,s,_,_⟩ := weightLaw m true
  obtain ⟨_,_,_,_,_,_,_,_,z,_,_⟩ := weightLaw m false
  exact (show false ≠ true by decide) (z.mp ((h false).mp ((h true).mpr (s.mpr rfl))))

theorem agreement (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (t : Bool) :
    let x := start m t false
    let w := written x
    (balanced (here x) ↔ cls C w = (alignTwo C hr site).carrier) ∧
    (balanced (here x) ↔ swapJ (here w) = joint (-1,0) (here w)) := by
  obtain ⟨_,_,_,_,_,_,_,_,k,_,_⟩ := weightLaw m t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,f⟩ := Raw267.named C hc hr m true t
  exact ⟨k.trans f.symm,k.trans e.symm⟩

end Seeker.Balance268
