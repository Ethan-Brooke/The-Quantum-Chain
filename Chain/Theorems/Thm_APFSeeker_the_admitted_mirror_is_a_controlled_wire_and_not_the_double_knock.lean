/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_the_admitted_mirror_is_a_controlled_wire_and_not_the_double_knock
title: A controlled reflection preserves the full task and bill but differs from the double knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: A controlled reflection preserves the full task and bill but differs from the double knock. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_control_after_one_knock_negates_just_the_second_output_on_every_held_heading
import Theorems.Thm_APFSeeker_the_original_trial_realizes_every_relative_turn_and_only_one_keeps_the_copy

set_option autoImplicit false

namespace Seeker.Side251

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
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
theorem mirrorChart (m : Memory) (i : Bool) :
    let z := copiedStart (cutAt m i)
    ∃ n : ℕ, n % 2 = 1 ∧ chart i (reading z 0) 0 n (controlled z) ∧
      (high (controlled z) ↔ i = true) ∧ (high (nextBoth (controlled z)) ↔ i = false) := by
  intro z
  obtain ⟨s,k,g,_,_⟩ := seed m i
  obtain ⟨p,h,_,l,b,_⟩ := response z s
  have a : reading z 1 = reading z 0 := congrArg readD (originOfPair (cutAt m i)).2.2.1
  have n : ∃ j : ℕ, j % 2 = 1 ∧ mirror (reading z 0) = Ancestry250.along j (reading z 0) := by
    rcases (crossing (reading z 0)).2 with t | t
    · exact ⟨1,rfl,t⟩
    · exact ⟨3,rfl,t⟩
  obtain ⟨j,c,d⟩ := n
  have ch : chart i (reading z 0) 0 j (controlled z) :=
    ⟨h,k,g,l,b.trans ((congrArg mirror a).trans d)⟩
  have e : high (controlled z) ↔ i = true := by
    rw [onChart ch rfl,← d]
    exact (show ∀ x : D, ∀ t : Bool, (x.1 == (mirror x).1) = t ↔ t = true by decide) _ _
  have q := (twoViews ch rfl).2.mpr c
  exact ⟨j,c,ch,e,not_iff_not.mp
    (q.symm.trans (e.trans (by cases i <;> decide)))⟩

theorem controlledTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i)) :
    let z := copiedStart (cutAt m i)
    let y := controlled z
    let u := (w.append onset).append controlWord
    let p := packetAt (frameGain (reading z 0) i) i
    let q := packetAt (frameGain (J (reading z 0)) i) i
    Executes step u x y ∧ firstOf y.2 = firstOf z.2 ∧ y.1 = z.1 ∧ stable y ∧
    reading y 1 = mirror (reading z 1) ∧ reading y 1 ≠ reading (delayed z) 1 ∧
    (high y ↔ i = true) ∧ (high (nextBoth y) ↔ i = false) ∧
    full C hr y p ∧ full C hr (nextBoth y) q ∧
    InClass C gTwo x ⟨gTwo,u.append service⟩ ∧
    InClass C gTwo x ⟨gTwo,(u.append coupled).append service⟩ ∧
    history C hr x (u.append service) (ready (launch p)) keys 3 ∧
    history C hr x ((u.append coupled).append service) (ready (launch q)) keys 3 := by
  intro z y u p q
  obtain ⟨k,h,_⟩ := named251 C hc hr a
  obtain ⟨go,st,f,_,b,l⟩ := response z h
  obtain ⟨_,_,ch,e,t⟩ := mirrorChart m i
  have v : Executes step u x y := (executes_append step _ _ _ _).mpr ⟨_,k,go.1⟩
  obtain ⟨e',ch'⟩ := jointChart ch
  have v' : Executes step (u.append coupled) x (nextBoth y) :=
    (executes_append step _ _ _ _).mpr ⟨_,v,e'⟩
  obtain ⟨p₀,_,p₁,p₂⟩ := priceAll C hc hr ch v
  obtain ⟨q₀,_,q₁,q₂⟩ := priceAll C hc hr ch' v'
  exact ⟨v,f,go.2.2,st,b,l,e,t,p₀,q₀,p₁,q₁,p₂,q₂⟩

end Seeker.Side251
