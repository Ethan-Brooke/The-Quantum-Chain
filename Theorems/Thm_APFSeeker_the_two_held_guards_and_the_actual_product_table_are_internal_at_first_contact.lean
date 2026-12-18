/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_the_two_held_guards_and_the_actual_product_table_are_internal_at_first_contact
title: The unturned reading and the saved sign determine both samples before the writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: The unturned reading and the saved sign determine both samples before the writer. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_untouched_companion_is_recoverable_from_the_turned_modulator_alone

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

theorem contactReadings (s : Room) :
    current (localRing s) = headRead s ∧
    unturned (localRing s) = reverseD (current (localRing s)) ∧
    unturned (localRing s) = reading (Return.settled s) 0 ∧
    reading (startRow s) 1 = unturned (localRing s) ∧ saved (localRing s) = tag s := by
  obtain ⟨_,_,_,h,c,p,_⟩ := enter s
  have w : unturned (localRing s) = reading (captured s) 0 :=
    congrArg current (earlierRing s).1
  have t : current (localRing s) = J (reading (captured s) 0) :=
    actualTurn 0 (captured s).2 (h 0)
  have a : headRead s = J (reading (captured s) 0) := (east s).2.2.2.2.2.2.1
  have e : (localRing s).1 = (firstOf (captured s).2).1 :=
    (outside (localRing s)).trans (congrArg Prod.fst (earlierRing s).1)
  refine ⟨t.trans a.symm,?_,w.trans (congrArg readD (c 0)),?_,?_⟩
  · rw [t,w]
    exact (show ∀ d : D, d = reverseD (J d) by decide) _
  · exact (Raw243.unselected 0 1 (captured s).2 (by decide)).trans
      ((congrArg readD ((c 1).trans (c 0).symm)).trans w.symm)
  · exact (congrArg value (congrFun e 0)).trans p

theorem sampleValues (s : Room) :
    let f := localRing s
    let h := current f
    let d := aim h (saved f)
    reading (selectedRow s) 0 = d ∧ reading (selectedRow s) 1 = h ∧
    reading (secondRow s) 0 = rev d ∧ reading (secondRow s) 1 = h ∧
    table s = inferredTable f ∧
    tag (selectedRow s) = saved f ∧ tag (secondRow s) = !(saved f) := by
  intro f h d
  obtain ⟨e,_,_,_,r⟩ := contactReadings s
  obtain ⟨_,st,l,v⟩ := middle s
  have a : reading (selectedRow s) 0 = d :=
    l.trans (congrArg₂ aim e.symm r.symm)
  have b : reading (selectedRow s) 1 = h := v.trans e.symm
  have p : reading (secondRow s) 0 = rev d :=
    (Raw243.twiceSelected 0 (selectedRow s).2 st).trans (congrArg rev a)
  have k (t : Room) : reading (after 0 t) 1 = reading t 1 :=
    Raw243.unselected 0 1 _ (by decide)
  have q : reading (secondRow s) 1 = h :=
    (k (after 0 (selectedRow s))).trans ((k (selectedRow s)).trans b)
  have u (t : Room) (ht : stable t) :
      tag t = ((reading t 0).1 == (reading t 1).1) := Origin248.heldTag t ht
  refine ⟨a,b,p,q,?_,?_,?_⟩
  · exact (samples s).2.2.trans (congrArg₂ pairRead (congrArg₂ aim e.symm r.symm) e.symm)
  · rw [u _ st,a,b]
    exact (commonTurn h (saved f)).2
  · rw [u _ (samples s).2.1,p,q]
    exact (show ∀ (x : D) (z : Bool), ((rev (aim x z)).1 == x.1) = !z by decide) _ _

end Seeker.Reference252
