/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_one_and_the_same_earlier_room_permits_both_answers_whenever_it_permits_either
title: No productive initial state alone forces agreement across all admitted preparations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: No productive initial state alone forces agreement across all admitted preparations. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_calibrated_blank_inlet_has_exactly_eight_possible_earlier_fields

set_option autoImplicit false

namespace Seeker.Origins253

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
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)

theorem orders (z : Room) (h : stable z) :
    let a := copiedStart (Ancestry250.delayed z)
    let b := Ancestry250.delayed (copiedStart z)
    paidRun (otherTwice.append onset) z a ∧
    paidRun (onset.append otherTwice) z b ∧
    charge (otherTwice.append onset) = charge (onset.append otherTwice) ∧
    headRead a = headRead z ∧ headRead b = headRead z ∧
    tag a = true ∧ tag b = false := by
  intro a b
  obtain ⟨l,t,_,_,d,_⟩ := companion z h
  obtain ⟨r,_,_,e,g⟩ := originOfPair (Ancestry250.delayed z)
  obtain ⟨p,u,_,f,k⟩ := originOfPair z
  obtain ⟨q,_,_,_,c,m⟩ := companion (copiedStart z) u
  exact ⟨combine l r,combine p q,by rw [charge_append,charge_append,Finset.union_comm],
    e.trans d,c.trans f,g,m.trans (congrArg Bool.not k)⟩

theorem costedOrder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {m : Memory} {i : Bool} {w u : W}
    (e : Executes step w x (cutAt m i)) (f : paidRun u (cutAt m i) y)
    (h : headRead y = headRead (cutAt m i)) :
    y = cutAt y.2 i ∧ leg C hr x (w.append u) y.2 i ∧
    saved (localRing y) = tag y ∧ (high y ↔ tag y = earlierSign x.1.2) ∧
    history C hr x ((w.append u).append service) (ready (launch (packetAt (gainFor m i) i))) keys 3 := by
  have g : gainFor y.2 i = gainFor m i := by
    rw [inputGain y,h]
    exact (inputGain (cutAt m i) i).symm
  have d : y = cutAt y.2 i := by
    refine Prod.ext ?_ rfl
    change y.1 = ((fun _ => false),inlet (packetAt (gainFor y.2 i) i))
    rw [g]
    exact f.2.2
  have v : Executes step (w.append u) x (cutAt y.2 i) :=
    (executes_append step _ _ _ _).mpr ⟨_,e,Eq.mp (congrArg (Executes step u (cutAt m i)) d) f.1⟩
  have l := priced C hc hr v
  have q := (residue (show reachable C hr x y.2 i from ⟨_,l⟩)).2
  have t := (readSame (s := entrance y.2 true) (t := y) rfl).2
  refine ⟨d,l,(contactReadings y).2.2.2.2,(congrArg high d).to_iff.trans
    (q.trans (iff_of_eq (congrArg (· = earlierSign x.1.2) t))),?_⟩
  rw [← g]
  exact l.2.2.2.2.2

theorem swapped (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} {w : W} (e : Executes step w x (cutAt m i)) :
    let s := cutAt m i
    let z := copiedStart s
    let a := copiedStart (Ancestry250.delayed z)
    let b := Ancestry250.delayed (copiedStart z)
    let u := onset.append (otherTwice.append onset)
    let v := onset.append (onset.append otherTwice)
    let y := ready (launch (packetAt (gainFor m i) i))
    Executes step (w.append onset) x z ∧ context89 z.2 1 = context89 z.2 0 ∧
    charge u = charge v ∧ a.1 = b.1 ∧ headRead a = headRead b ∧
    saved (localRing a) = true ∧ saved (localRing b) = false ∧
    (high a ↔ earlierSign x.1.2 = true) ∧ (high b ↔ earlierSign x.1.2 = false) ∧
    a = cutAt a.2 i ∧ b = cutAt b.2 i ∧
    leg C hr x (w.append u) a.2 i ∧ leg C hr x (w.append v) b.2 i ∧
    history C hr x ((w.append u).append service) y keys 3 ∧
    history C hr x ((w.append v).append service) y keys 3 := by
  intro s z a b u v y
  obtain ⟨p,h,same,r,_⟩ := originOfPair s
  obtain ⟨l,k,c,d,g,f,t⟩ := orders z h
  obtain ⟨aa,la,ra,qa,ha⟩ := costedOrder C hc hr e (combine p l) (d.trans r)
  obtain ⟨bb,lb,rb,qb,hb⟩ := costedOrder C hc hr e (combine p k) (g.trans r)
  have ch : charge u = charge v := by unfold u v; rw [charge_append,charge_append onset,c]
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,e,p.1⟩,same,ch,
    l.2.2.trans k.2.2.symm,d.trans g.symm,ra.trans f,rb.trans t,?_,?_,aa,bb,la,lb,ha,hb⟩
  · exact qa.trans ((iff_of_eq (congrArg (· = earlierSign x.1.2) f)).trans eq_comm)
  · exact qb.trans ((iff_of_eq (congrArg (· = earlierSign x.1.2) t)).trans eq_comm)

end Seeker.Origins253
