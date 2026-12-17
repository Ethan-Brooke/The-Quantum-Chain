/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_the_joint_knock_preserves_a_correlated_pair_of_held_headings
title: A shared turn preserves the relative sign on equal or opposite held readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: A shared turn preserves the relative sign on equal or opposite held readings. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_knocking_only_the_second_ring_twice_flips_the_saved_bit_and_leaves_the_first_row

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
theorem rotates : ∀ (x : D) (i : Bool),
    turnJ (packetAt (output (if i then rev x else x)) i) =
      packetAt (output (if i then rev (J x) else J x)) i := by
  decide +kernel

theorem inputGain (z : Room) (i : Bool) :
    gainFor z.2 i = output (if i then rev (headRead z) else headRead z) := by
  have h := (readSame (s := entrance z.2 i) (t := z) rfl).1
  unfold gainFor
  rw [h]

theorem exchange (i : Bool) (g k : ℤ × ℤ) (u v : D)
    (p : g = output (if i then rev u else u))
    (q : k = output (if i then rev v else v)) (d : v = J u) :
    turnField (inlet (packetAt g i)) = inlet (packetAt k i) := by
  subst g
  subst k
  subst v
  exact (atTurn _).trans (congrArg inlet (rotates u i))

theorem advance (z t : Room) (i : Bool)
    (a : z = cutAt z.2 i) (k : t.1.1 = z.1.1)
    (f : t.1.2 = turnField z.1.2) (s : headRead t = J (headRead z)) :
    t = cutAt t.2 i := by
  have p : z.1.2 = inlet (packetAt (gainFor z.2 i) i) :=
    congrArg (fun x : Room => x.1.2) a
  have b : t.1.1 = fun _ => false := k.trans (congrArg (fun x : Room => x.1.1) a)
  have u := exchange i _ _ _ _ (inputGain z i) (inputGain t i) s
  have e := f.trans ((congrArg turnField p).trans u)
  exact Prod.ext (Prod.ext b e) rfl

theorem follow (z : Room) (i b : Bool)
    (a : z = cutAt z.2 i) (h : stable z) (r : (view z).2.1 = aim (view z).1 b) :
    ∃ t, Executes step coupled z t ∧ t = cutAt t.2 i ∧ stable t ∧
      (view t).2.1 = aim (view t).1 b ∧ headRead t = J (headRead z) := by
  obtain ⟨t,e,h',v,k⟩ := spinRun z h
  have l : (view t).1 = J (view z).1 := congrArg Prod.fst v
  have u : (view t).2.1 = J (view z).2.1 := congrArg (fun p => p.2.1) v
  have f : t.1.2 = turnField z.1.2 := congrArg (fun p => p.2.2) v
  have s : headRead t = J (headRead z) :=
    (heldHead t h').trans ((congrArg J l).trans (congrArg J (heldHead z h).symm))
  refine ⟨t,e,advance z t i a k f s,h',?_,s⟩
  exact u.trans (((congrArg J r).trans (commonTurn _ _).1).trans
    (congrArg (fun d => aim d b) l.symm))

end Seeker.Ancestry250
