/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_the_held_clock_and_the_received_sign_have_different_return_laws
title: On the held trial one clock cycle reverses the hidden output and preserves the incoming relative sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: On the held trial one clock cycle reverses the hidden output and preserves the incoming relative sign. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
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

theorem e4Step (s : Room) (h : stable s) :
    (view (nextBoth s)).1 = APFPaper5.K2.RunOfKnocks.knock (view s).1 ∧
    (view (nextBoth s)).1 = readD (APFPaper5.K1.SideAndRing.knock (context89 s.2 0)) := by
  obtain ⟨_,⟨_,⟨_,rfl⟩,rfl⟩,_,v,_⟩ := spinRun s h
  have u : (view (nextBoth s)).1 = J (view s).1 := congrArg Prod.fst v
  exact ⟨u,u.trans (APFOccupant.MobiusCounter.the_knock_is_the_two_stage_Mobius_counters_step
    (context89 s.2 0) (h 0)).symm⟩

theorem onTrial (n : ℕ) (s : Room) (i : Bool) (h : stable s) (q : s = cutAt s.2 i) :
    Executes step (turns n) s (ride n s) ∧ stable (ride n s) ∧
    ride n s = cutAt (ride n s).2 i ∧
    along s n = (APFPaper5.K2.RunOfKnocks.knock^[n]) (view s).1 ∧
    earlierSign (ride n s).1.2 = i := by
  induction n generalizing s with
  | zero =>
    have a : Executes step (.nil gTwo) s (cutAt s.2 i) := q
    exact ⟨rfl,h,q,rfl,(earlier a).2.2.2⟩
  | succ n ih =>
    obtain ⟨_,⟨_,⟨_,rfl⟩,rfl⟩,g,_,_⟩ := spinRun s h
    have d : stable (nextBoth s) := g
    have u : headRead (nextBoth s) = J (headRead s) :=
      (heldHead _ d).trans ((congrArg J (e4Step s h).1).trans (congrArg J (heldHead s h).symm))
    have e := Ancestry250.advance s (nextBoth s) i q rfl rfl u
    obtain ⟨k,z,a,b,l⟩ := ih _ d e
    exact ⟨⟨_,⟨trivial,rfl⟩,k⟩,z,a,b.trans
      (congrArg (APFPaper5.K2.RunOfKnocks.knock^[n]) (e4Step s h).1),l⟩

theorem twist (s : Room) (i : Bool) (h : stable s) (q : s = cutAt s.2 i) (n : ℕ) :
    dial (along s (n+2)) = dial (along s n) ∧
    (along s (n+2)).2 = !(along s n).2 ∧
    along s (n+4) = along s n ∧
    earlierSign (ride (n+2) s).1.2 = earlierSign (ride n s).1.2 := by
  have a := onTrial n s i h q
  have b := onTrial (n+2) s i h q
  have c := onTrial (n+4) s i h q
  rw [a.2.2.2.1,b.2.2.2.1,c.2.2.2.1]
  obtain ⟨p,r,t⟩ :=
    once_round_the_clock_the_hidden_bit_comes_back_crossed_and_twice_round_it_comes_back
      (view s).1 n
  exact ⟨p,r,t,b.2.2.2.2.trans a.2.2.2.2.symm⟩

end Seeker.Source254
