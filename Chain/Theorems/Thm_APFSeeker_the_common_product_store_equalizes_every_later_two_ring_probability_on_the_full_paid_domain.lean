/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_common_product_store_equalizes_every_later_two_ring_probability_on_the_full_paid_domain
title: One chosen product storage equalizes the profiles and all later two-ring probabilities on their paid domain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: One chosen product storage equalizes the profiles and all later two-ring probabilities on their paid domain. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_complex_measurement_law_is_normalized_and_the_quarter_phase_test_separates_the_two_turns
import Theorems.Thm_APFSeeker_equal_remaining_profiles_on_one_served_grid_give_the_same_full_object_and_every_physical_reading

set_option autoImplicit false

namespace Seeker.Prediction312
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder


theorem subsequent {C : NNReal} {x y : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v)
    (ka : keys ⊆ charge w) (kb : keys ⊆ charge v)
    (u : Word Fr gTwo gTwo) {s : Room}
    (a : Executes step (w.append u) x s)
    (ad : InClass C gTwo x ⟨gTwo,w.append u⟩) :
    InClass C gTwo y ⟨gTwo,v.append u⟩ ∧
    ∃ t, Executes step (v.append u) y t ∧ chance s = chance t := by
  obtain ⟨bd,t,b,h,_⟩ := follow e ka kb u a ad
  refine ⟨bd,t,b,?_⟩
  unfold chance
  rw [ringNumber (s := s) (t := t) h]

theorem joined {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (grid : s.1 = t.1) (same : reading s = reading t) :
    let a := w.append (storeWord none)
    let b := v.append (storeWord none)
    let r := stored none s
    let z := stored none t
    paid C hr x a r ∧ paid C hr y b z ∧ remaining C x a = remaining C y b ∧
    InClass C gTwo r = InClass C gTwo z ∧ chance r = chance z ∧
    ∀ (u : Word Fr gTwo gTwo) (f : Room), Executes step (a.append u) x f →
      InClass C gTwo x ⟨gTwo,a.append u⟩ →
      InClass C gTwo y ⟨gTwo,b.append u⟩ ∧
      ∃ d, Executes step (b.append u) y d ∧ chance f = chance d := by
  intro a b r z
  have pa := (fixedPaid p).1
  have pb := (fixedPaid q).1
  have e : remaining C x a = remaining C y b := by
    funext u
    exact propext ((Seeker.Keep233.quotient p q grid).mpr same u.1 u.2)
  have ca : keys ⊆ charge a := by rw [show charge a = keys from pa.2.2.2.1]
  have cb : keys ⊆ charge b := by rw [show charge b = keys from pb.2.2.2.1]
  exact ⟨pa,pb,e,(lift pa pb grid e).2,complexReturn e pa.1 pb.1 pa.2.1 pb.2.1 ca cb,
    fun u _ => subsequent e ca cb u⟩

end Seeker.Prediction312
