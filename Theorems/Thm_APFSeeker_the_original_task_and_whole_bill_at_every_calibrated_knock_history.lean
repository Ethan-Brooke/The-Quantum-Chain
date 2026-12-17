/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_the_original_task_and_whole_bill_at_every_calibrated_knock_history
title: Every calibrated interleaving returns to full B06 service with both prices and future guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Every calibrated interleaving returns to full B06 service with both prices and future guards. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_companion_residue_is_necessary_and_sufficient_for_agreement_through_the_next_joint_turn
import Theorems.Thm_APFSeeker_two_exact_preparations_have_a_common_earlier_room_if_and_only_if_the_field_signs_agree
import Theorems.Thm_APFSeeker_the_two_branches_of_a_single_copy_survive_arbitrary_later_shared_turns

set_option autoImplicit false

namespace Seeker.Ancestry250

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
theorem priceAll (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x s : Room} {u : W} {i : Bool} {d : D} {a b : ℕ}
    (h : chart i d a b s) (e : Executes step u x s) :
    let p := packetAt (frameGain d i) i
    full C hr s p ∧ InClass C gTwo x ⟨gTwo,u⟩ ∧
    InClass C gTwo x ⟨gTwo,u.append service⟩ ∧
    history C hr x (u.append service) (ready (launch p)) keys 3 := by
  intro p
  have nz : frameGain d i ≠ (0,0) := nonzero _
  have q := asInput h
  have tr := fullTrial C hc hr (frameGain d i) nz s.2 i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := fullTrial C hc hr (frameGain d i) nz s.2 i
  have f := Eq.mp (congrArg (Executes step u x) q) e
  obtain ⟨v,w⟩ := spend C hc hr u service f r
  exact ⟨Eq.mpr (congrArg (fun z => full C hr z p) q) tr,v,
    w.2.2.2.2.1.mpr (Fork240.capacity C hc),w⟩

theorem named250 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i))
    (xs : List Move) :
    let z := copiedStart (cutAt m i)
    let d := position xs (view z).1
    let u := (w.append onset).append (word xs)
    let p := packetAt (frameGain d i) i
    let q := packetAt (frameGain (J d) i) i
    ∃ t, Executes step (w.append onset) x z ∧
      context89 z.2 1 = context89 z.2 0 ∧ Executes step (word xs) z t ∧
      Executes step coupled t (nextBoth t) ∧
      (Agree (0,0) site bottom (startRow t) ↔ xs.count (some 0) % 4 = 0) ∧
      (Agree (0,0) site bottom (startRow (nextBoth t)) ↔ xs.count (some 0) % 4 = 0) ∧
      (xs.count (some 0) % 4 = 0 →
        (inStep t ↔ xs.count (some 1) % 4 = if earlierSign x.1.2 then 0 else 2) ∧
        ((high t ↔ ¬ high (nextBoth t)) ↔ xs.count (some 1) % 2 = 1)) ∧
      full C hr t p ∧ full C hr (nextBoth t) q ∧
      InClass C gTwo x ⟨gTwo,u.append service⟩ ∧
      InClass C gTwo x ⟨gTwo,(u.append coupled).append service⟩ ∧
      history C hr x (u.append service) (ready (launch p)) keys 3 ∧
      history C hr x ((u.append coupled).append service) (ready (launch q)) keys 3 := by
  intro z d u p q
  obtain ⟨e,_,same,_⟩ := originOfPair (cutAt m i)
  have b : Executes step (w.append onset) x z :=
    (executes_append step _ _ _ _).mpr ⟨_,a,e.1⟩
  obtain ⟨t,f,k⟩ := traverse xs (seed m i)
  have h : chart i d (xs.count (some 0)) (xs.count (some 1)) t := by
    simpa only [Nat.zero_add] using k
  obtain ⟨j,l⟩ := jointChart h
  have c : Executes step u x t := (executes_append step _ _ _ _).mpr ⟨_,b,f⟩
  have c' : Executes step (u.append coupled) x (nextBoth t) :=
    (executes_append step _ _ _ _).mpr ⟨_,c,j⟩
  obtain ⟨p₀,_,p₁,p₂⟩ := priceAll C hc hr h c
  obtain ⟨q₀,_,q₁,q₂⟩ := priceAll C hc hr l c'
  refine ⟨t,b,same,f,j,(firstIff h).1,(firstIff l).1,?_,p₀,q₀,p₁,q₁,p₂,q₂⟩
  rw [(earlier a).2.2.2]
  exact twoViews h

end Seeker.Ancestry250
