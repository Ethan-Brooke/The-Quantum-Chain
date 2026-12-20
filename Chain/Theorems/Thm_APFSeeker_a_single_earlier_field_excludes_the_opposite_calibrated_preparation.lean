/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_a_single_earlier_field_excludes_the_opposite_calibrated_preparation
title: One earlier field fixes the sign for all arrivals regardless of history or memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: One earlier field fixes the sign for all arrivals regardless of history or memory. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoCalibratedStartsAndAnOriginalHistoryIntoEither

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
theorem low (m : Memory) (i : Bool) :
    Agree (0,0) site bottom (startRow (cutAt m i)) :=
  (calibrated (gainFor m i) m i).1.mpr rfl

theorem uniqueStart (g : ℤ × ℤ) (m : Memory) (i : Bool)
    (a : Agree (0,0) site bottom (startRow (startAtGain g m i))) :
    g = gainFor m i := (calibrated g m i).1.mp a

theorem earlier {c : Ctx} {x : St c} {m : Memory} {i : Bool} {w : Word Fr c gTwo}
    (a : Executes step w x (cutAt m i)) :
    diagonal x.1.2 ∧ (counts w).2 = 0 ∧
    (turnField^[(counts w).1]) x.1.2 = inlet (packetAt (gainFor m i) i) ∧
    earlierSign x.1.2 = i :=
  beforeContact w a (low m i)

theorem oneOrigin {c d : Ctx} {x : St c} {y : St d} {m n : Memory} {i j : Bool}
    {w : Word Fr c gTwo} {v : Word Fr d gTwo} (e : x.1.2 = y.1.2)
    (a : Executes step w x (cutAt m i)) (b : Executes step v y (cutAt n j)) :
    i = j :=
  (earlier a).2.2.2.symm.trans ((congrArg earlierSign e).trans (earlier b).2.2.2)

theorem priced (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i)) :
    leg C hr x w m i := by
  obtain ⟨f,_,_,_,_,_,p,q,h⟩ := earlierTrial C hc hr w a (low m i)
  exact ⟨a,p,low m i,f,q,h⟩

theorem residue {C : NNReal} {hr : Respects C} {x : Room} {m : Memory} {i : Bool}
    (r : reachable C hr x m i) :
    earlierSign x.1.2 = i ∧
    (high (cutAt m i) ↔ tag (entrance m true) = earlierSign x.1.2) := by
  obtain ⟨_,a,_,lo,_⟩ := r
  have h := (earlier a).2.2.2
  have k : high (cutAt m i) ↔ tag (cutAt m i) = i :=
    (show bothRows (cutAt m i) ↔ high (cutAt m i) from and_iff_right lo).symm.trans
      (((matchRule _ _ i).1.trans (and_iff_right lo)).trans (timing _ i))
  have t := (readSame (s := cutAt m i) (t := entrance m true) rfl).2
  exact ⟨h,k.trans (iff_of_eq (congrArg₂ (fun b d : Bool => b = d) t h.symm))⟩

end Seeker.Ancestry250
