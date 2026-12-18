/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_the_lower_contact_leaves_exactly_one_unknown_field_bit
title: One additional real sign at the same incoming corner recovers the entire calibrated packet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: One additional real sign at the same incoming corner recovers the entire calibrated packet. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_held_guards_and_the_actual_product_table_are_internal_at_first_contact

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

theorem oneMore (u : D) (i : Bool) :
    (u.1 == decide (((inlet (packetAt (output (if i then rev u else u)) i) site bottom).2.r) < 0)) = i := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> cases i <;> rfl

theorem decode {g : ℤ × ℤ} {m : Memory} {i : Bool}
    (h : Agree (0,0) site bottom (startRow (startAtGain g m i))) :
    let s := startAtGain g m i
    let f := localRing s
    let b := nextBit (startRow s)
    signedBy f b = i ∧ fitted f b = packetAt g i ∧
    (startRow s).1.2 = inlet (fitted f b) ∧ (high s ↔ saved f = signedBy f b) := by
  intro s f b
  obtain ⟨p,_,_,_,q⟩ := contactReadings s
  have e : g = output (if i then rev (current f) else current f) := by
    change g = output (if i then rev (current (localRing s)) else current (localRing s))
    rw [p]
    exact (contacts g m i).1.mp h
  have u : (startRow s).1.2 = inlet (packetAt g i) := congrArg Prod.snd (east s).1.2.2
  have a : signedBy f b = i := by
    change ((current f).1 == decide (((startRow s).1.2 site bottom).2.r < 0)) = i
    rw [u,e]
    exact oneMore (current f) i
  have y : fitted f b = packetAt g i := by
    rw [fitted,a,← e]
  have x : bothRows s ↔ high s := and_iff_right h
  have k : high s ↔ tag s = i :=
    x.symm.trans (((matchRule g m i).1.trans (and_iff_right h)).trans (timing s i))
  exact ⟨a,y,u.trans (congrArg inlet y.symm),
    k.trans (iff_of_eq (congrArg₂ (fun x z : Bool => x = z) q.symm a.symm))⟩

theorem sameCut {g k : ℤ × ℤ} {m n : Memory} {i j : Bool}
    (a : Agree (0,0) site bottom (startRow (startAtGain g m i)))
    (b : Agree (0,0) site bottom (startRow (startAtGain k n j))) :
    let x := startAtGain g m i
    let y := startAtGain k n j
    startRow x = startRow y ↔
      localRing x = localRing y ∧ nextBit (startRow x) = nextBit (startRow y) := by
  intro x y
  refine ⟨fun h => ⟨congrArg (fun r : Room => firstOf r.2) h,congrArg nextBit h⟩,?_⟩
  rintro ⟨r,v⟩
  have field : (startRow x).1.2 = (startRow y).1.2 :=
    (decode a).2.2.1.trans ((congrArg inlet (congrArg₂ fitted r v)).trans (decode b).2.2.1.symm)
  have book : (startRow x).1.1 = (startRow y).1.1 :=
    (congrArg Prod.fst (east x).1.2.2).trans (congrArg Prod.fst (east y).1.2.2).symm
  exact Prod.ext (Prod.ext book field) ((enoughForBoth x y).mp r)

end Seeker.Reference252
