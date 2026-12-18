/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_the_incoming_sign_labels_exactly_two_orbits_of_the_shared_turn
title: Two source fields are related by shared turns exactly when their relative signs agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: Two source fields are related by shared turns exactly when their relative signs agree. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheClockAndTheIncomingSign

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

theorem signOfFeed (p : Label) : earlierSign (feed p) = p.2 :=
  congrArg Prod.snd (fromLabel p)

theorem fieldOrbit {x y : Room} (a : possible x) (b : possible y) :
    sameOrbit x y ↔ earlierSign x.1.2 = earlierSign y.1.2 := by
  obtain ⟨_,⟨h,i⟩,e⟩ := a
  obtain ⟨_,⟨g,j⟩,f⟩ := b
  unfold sameOrbit
  rw [e,f,signOfFeed,signOfFeed]
  change (∃ k : ℕ, k < 4 ∧ (turnField^[k]) (feed (h,i)) = feed (g,j)) ↔ i = j
  constructor
  · rintro ⟨k,_,p⟩
    have u : feed ((J^[k]) h,i) = feed (g,j) := (orbitStep h i k).symm.trans p
    exact congrArg Prod.snd (feedInjective u)
  · rintro rfl
    obtain ⟨k,d,hk⟩ := Ancestry250.four h g
    refine ⟨k,d,?_⟩
    exact (orbitStep h i k).trans (congrArg (fun a => feed (a,i)) hk)

theorem priorSign {x : Room} {i : Bool} (e : x = cutAt x.2 i) :
    earlierSign x.1.2 = i :=
  (earlier (w := .nil gTwo) (x := x) (m := x.2) (i := i) e).2.2.2

theorem commonSource (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {i j : Bool} (a : x = cutAt x.2 i) (b : y = cutAt y.2 j) :
    fromOne C hr x y ↔ earlierSign x.1.2 = earlierSign y.1.2 := by
  constructor
  · rintro ⟨z,u,v,p,q,h,k⟩
    exact (priorSign p).trans ((residue h).1.symm.trans
      ((residue k).1.trans (priorSign q).symm))
  · intro t
    have r : reachable C hr x x.2 i := ⟨.nil _,priced C hc hr a⟩
    exact ⟨x,i,j,a,b,r,(fromAnyAncestor C hc hr r y.2 j).mpr ((priorSign b).symm.trans t.symm)⟩

end Seeker.Source254
