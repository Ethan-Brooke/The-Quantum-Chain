/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_one_copy_of_the_held_ring_can_supply_either_setting_without_changing_the_field
title: Both mark settings can descend from the same literal duplication of the first ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Both mark settings can descend from the same literal duplication of the first ring. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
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
theorem originOfPair (s : Room) :
    paidRun onset s (copiedStart s) ∧ stable (copiedStart s) ∧
    context89 (copiedStart s).2 1 = context89 (copiedStart s).2 0 ∧
    headRead (copiedStart s) = headRead s ∧ tag (copiedStart s) = true := by
  obtain ⟨e,k,g,h,c,_⟩ := enter s
  have same := (c 1).trans (c 0).symm
  have a : (view (copiedStart s)).2.1 = (view (copiedStart s)).1 := congrArg readD same
  obtain ⟨_,_,_,_,_,_,b,_⟩ := east s
  refine ⟨⟨e,k,g⟩,h,same,(heldHead _ h).trans b.symm,?_⟩
  rw [Origin248.heldTag (copiedStart s) h,a]
  exact beq_self_eq_true _

theorem bothHistories (s : Room) (b : Bool) :
    let z := pairRoom s b
    paidRun (choosePair b) s z ∧ stable z ∧
    headRead z = headRead s ∧ tag z = b := by
  obtain ⟨a,h,_,e,k⟩ := originOfPair s
  cases b
  · obtain ⟨p,q,_,_,r,t⟩ := companion (copiedStart s) h
    exact ⟨combine a p,q,r.trans e,t.trans (congrArg Bool.not k)⟩
  · exact ⟨a,h,e,k⟩

theorem sameGain {m : Memory} {i : Bool} (b : Bool) :
    let z := pairRoom (cutAt m i) b
    gainFor z.2 i = gainFor m i ∧ z = cutAt z.2 i := by
  intro z
  obtain ⟨p,_,a,_⟩ := bothHistories (cutAt m i) b
  have e : headRead (entrance z.2 i) = headRead (entrance m i) :=
    (readSame (s := entrance z.2 i) (t := z) rfl).1.trans
      (a.trans (readSame (s := cutAt m i) (t := entrance m i) rfl).1)
  have u : gainFor z.2 i = gainFor m i := by unfold gainFor; rw [e]
  refine ⟨u,Prod.ext ?_ rfl⟩
  change z.1 = ((fun _ => false),inlet (packetAt (gainFor z.2 i) i))
  rw [u]
  exact p.2.2

end Seeker.Ancestry250
