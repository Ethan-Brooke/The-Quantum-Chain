/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_the_two_signs_survive_every_shared_clock_cycle_with_identical_source_marks
title: Every flight around the held clock admits both signs with literal equal source marks and full service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: Every flight around the held clock admits both signs with literal equal source marks and full service. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_held_clock_and_the_received_sign_have_different_return_laws

set_option autoImplicit false

namespace Seeker.Source254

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
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting

theorem canonicalHeld (d e : D) (i : Bool) : stable (cutAt (canonical97 d e) i) := by
  obtain ⟨a,b⟩ := Held094.decode94 (RingTest.state d) (RingTest.state e)
  intro j
  fin_cases j
  · have p : context89 (canonical97 d e) 0 = RingTest.state d := a
    exact p.symm ▸ (RingTest.stateFacts d).1
  · have p : context89 (canonical97 d e) 1 = RingTest.state e := b
    exact p.symm ▸ (RingTest.stateFacts e).1

theorem selfCut (m : Memory) (i : Bool) : cutAt m i = cutAt (cutAt m i).2 i :=
  congrArg (fun r => cutAt r i) (show m = (cutAt m i).2 from rfl)

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (h : ∀ i, stable (cutAt m i)) (n : ℕ) (i : Bool) :
    let s := cutAt m i
    let t := ride n s
    stable t ∧ t = cutAt t.2 i ∧ earlierSign t.1.2 = i ∧ leg C hr s (turns n) t.2 i := by
  intro s t
  obtain ⟨a,d,q,_,u⟩ := onTrial n (cutAt m i) i (h i) (selfCut m i)
  exact ⟨d,q,u,priced C hc hr (Eq.mp (congrArg (Executes step (turns n) s) q) a)⟩

theorem sharedCost (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (n : ℕ) {x : Room} {i : Bool} (h : stable x) (e : x = cutAt x.2 i) :
    leg C hr x (turns n) (ride n x).2 i := by
  obtain ⟨a,_,q,_⟩ := onTrial n x i h e
  exact priced C hc hr (Eq.mp (congrArg (Executes step (turns n) x) q) a)

theorem oppositeContacts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {s t : Room} (a : s = cutAt s.2 true) (b : t = cutAt t.2 false) (e : s.2 = t.2) :
    high s ↔ ¬ high t := by
  have k : t = cutAt s.2 false := b.trans (congrArg (fun z => cutAt z false) e.symm)
  have c : high (cutAt s.2 true) ↔ ¬ high (cutAt s.2 false) :=
    (Reference252.twoTrials C hc hr s.2 true).2.2.2.2.2.2.1
  exact (congrArg high a).to_iff.trans (c.trans (not_congr (congrArg high k).to_iff.symm))

theorem paired (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} (h : stable x) (g : stable y) (a : x = cutAt x.2 true)
    (b : y = cutAt y.2 false) (eq : x.2 = y.2) (n : ℕ) :
    let s := ride n x
    let t := ride n y
    s.2 = t.2 ∧ earlierSign s.1.2 = true ∧ earlierSign t.1.2 = false ∧
    (high s ↔ ¬ high t) ∧ leg C hr x (turns n) s.2 true ∧ leg C hr y (turns n) t.2 false := by
  intro s t
  obtain ⟨u,_,p,_,r⟩ := onTrial n x true h a
  obtain ⟨v,_,q,_,k⟩ := onTrial n y false g b
  have e := (First224.separate (turns n) u v).1 eq
  exact ⟨e,r,k,oppositeContacts C hc hr p q e,
    sharedCost C hc hr n h a,sharedCost C hc hr n g b⟩

end Seeker.Source254
