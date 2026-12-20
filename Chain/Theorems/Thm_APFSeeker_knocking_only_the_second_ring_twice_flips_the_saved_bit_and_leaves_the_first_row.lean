/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_knocking_only_the_second_ring_twice_flips_the_saved_bit_and_leaves_the_first_row
title: A native half turn of the companion reverses the stored comparison and preserves the first heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: A native half turn of the companion reverses the stored comparison and preserves the first heading. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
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
theorem heldHead (x : Room) (h : stable x) :
    headRead x = J (view x).1 := by
  obtain ⟨_,_,_,l,_⟩ := Return.pairRun Return.order x
  have hx : APFPaper5.K1.SideAndRing.held (Return.L x) := h 0
  have e : Return.L (Return.settled x) = Return.L x :=
    l.trans (onHeld _ _ hx)
  exact (headCurrent x).trans (congrArg (fun d => J (readD d)) e)

theorem companion (z : Room) (h : stable z) :
    paidRun otherTwice z (delayed z) ∧ stable (delayed z) ∧
    (view (delayed z)).1 = (view z).1 ∧
    (view (delayed z)).2.1 = rev (view z).2.1 ∧
    headRead (delayed z) = headRead z ∧ tag (delayed z) = !(tag z) := by
  have st : stable (delayed z) := heldAfter 1 _ (heldAfter 1 _ h)
  have a : (view (delayed z)).1 = (view z).1 :=
    (Raw243.unselected 1 0 (after 1 z).2 (by decide)).trans
      (Raw243.unselected 1 0 z.2 (by decide))
  have b : (view (delayed z)).2.1 = rev (view z).2.1 := Raw243.twiceSelected 1 z.2 h
  refine ⟨combine (hitOne 1 z) (hitOne 1 _),st,a,b,?_,?_⟩
  · rw [heldHead _ st,heldHead _ h,a]
  · rw [Origin248.heldTag _ st,Origin248.heldTag _ h,a,b]
    exact (show ∀ u v : D, (u.1 == (rev v).1) = !(u.1 == v.1) by decide) _ _

end Seeker.Ancestry250
