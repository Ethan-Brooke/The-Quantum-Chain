/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_the_earlier_heading_is_read_again_by_three_further_knocks_under_the_same_bill
title: A three-knock continuation restores the unturned heading before the unchanged service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: A three-knock continuation restores the unturned heading before the unchanged service. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_original_modulator_recovers_its_entire_input_from_a_single_knock

set_option autoImplicit false

namespace Seeker.Reference252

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
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)

theorem actualLoop (s : Room) :
    paidRun three (startRow s) (returned s) ∧
    paidRun returnWord s (returned s) ∧ stable (returned s) ∧
    reading (returned s) 0 = unturned (localRing s) ∧
    reading (returned s) 0 = reading (captured s) 0 ∧
    reading (returned s) 1 = reading (captured s) 1 := by
  let t := captured s
  let a := after 0 t
  let b := after 0 a
  let c := after 0 b
  obtain ⟨_,h,_⟩ := originOfPair s
  have ha : stable a := heldAfter 0 _ h
  have hb : stable b := heldAfter 0 _ ha
  have hc : stable c := heldAfter 0 _ hb
  have p : paidRun three a (returned s) :=
    combine (hitOne 0 a) (combine (hitOne 0 b) (hitOne 0 c))
  have u : reading (returned s) 0 = reading t 0 := by
    have j₀ : reading a 0 = J (reading t 0) := actualTurn 0 _ (h 0)
    have j₁ : reading b 0 = J (reading a 0) := actualTurn 0 _ (ha 0)
    have j₂ : reading c 0 = J (reading b 0) := actualTurn 0 _ (hb 0)
    have j₃ : reading (returned s) 0 = J (reading c 0) := actualTurn 0 _ (hc 0)
    rw [j₃,j₂,j₁,j₀]
    exact (show ∀ d : D, J (J (J (J d))) = d by decide) _
  have v (r : Room) : reading (after 0 r) 1 = reading r 1 :=
    Raw243.unselected 0 1 _ (by decide)
  have q : unturned (localRing s) = reading t 0 := congrArg current (nativeEarlier t).1
  exact ⟨p,combine (east s).1 p,heldAfter 0 _ hc,u.trans q.symm,u,
    (v c).trans ((v b).trans ((v a).trans (v t)))⟩

theorem loopChart (m : Memory) (i : Bool) :
    let s := cutAt m i
    chart i (reading (captured s) 0) 4 0 (returned s) :=
  (markChart (markChart (markChart (markChart (seed m i)).1).1).1).1

theorem paidLoop (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (e : Executes step w x (cutAt m i)) :
    let s := cutAt m i
    let k := w.append returnWord
    let p := packetAt (gainFor m i) i
    Executes step k x (returned s) ∧
    reading (returned s) 0 = unturned (localRing s) ∧
    (high (returned s) ↔ i = true) ∧
    full C hr (returned s) p ∧ InClass C gTwo x ⟨gTwo,k⟩ ∧
    InClass C gTwo x ⟨gTwo,k.append service⟩ ∧
    history C hr x (k.append service) (ready (launch p)) keys 3 := by
  intro s k p
  obtain ⟨_,go,_,r,_⟩ := actualLoop s
  have a : Executes step k x (returned s) := (executes_append step _ _ _ _).mpr ⟨_,e,go.1⟩
  have g : frameGain (reading (captured s) 0) i = gainFor m i := by
    have j : headRead s = J (reading (captured s) 0) := (east s).2.2.2.2.2.2.1
    have v : gainFor m i = output (if i then rev (headRead s) else headRead s) :=
      inputGain s i
    rw [v,j]
    rfl
  have paid := priceAll C hc hr (loopChart m i) a
  dsimp only at paid
  change frameGain (reading (captured (cutAt m i)) 0) i = _ at g
  rw [g] at paid
  refine ⟨a,r,?_,paid⟩
  exact (onChart (loopChart m i) rfl).trans
    ((show ∀ (d : D) (b : Bool), (d.1 == d.1) = b ↔ b = true by decide) _ _)

end Seeker.Reference252
