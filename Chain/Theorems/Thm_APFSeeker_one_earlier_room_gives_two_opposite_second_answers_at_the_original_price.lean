/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_one_earlier_room_gives_two_opposite_second_answers_at_the_original_price
title: When the delivered memory may vary the same origin allows either second answer at the same first contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: When the delivered memory may vary the same origin allows either second answer at the same first contact. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_single_earlier_field_excludes_the_opposite_calibrated_preparation
import Theorems.Thm_APFSeeker_one_copy_of_the_held_ring_can_supply_either_setting_without_changing_the_field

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
theorem fork (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i))
    (b : Bool) :
    let s := cutAt m i
    let z := pairRoom s b
    let v := w.append (choosePair b)
    stable z ∧ z.1 = s.1 ∧ headRead z = headRead s ∧ tag z = b ∧
    z = cutAt z.2 i ∧
    leg C hr x v z.2 i ∧
    (high z ↔ b = earlierSign x.1.2) ∧
    history C hr x (v.append service) (ready (launch (packetAt (gainFor m i) i))) keys 3 := by
  intro s z v
  obtain ⟨p,h,r,t⟩ := bothHistories s b
  obtain ⟨g,u⟩ := sameGain (m := m) (i := i) b
  have e : Executes step v x (cutAt z.2 i) := by
    have q : Executes step v x z := (executes_append step w (choosePair b) _ _).mpr ⟨_,a,p.1⟩
    exact Eq.mp (congrArg (Executes step v x) u) q
  have paid := priced C hc hr e
  have q : high z ↔ tag z = i := by
    have c := low z.2 i
    have m₁ : bothRows (cutAt z.2 i) ↔ high (cutAt z.2 i) := and_iff_right c
    have m₂ : high (cutAt z.2 i) ↔ tag (cutAt z.2 i) = i :=
      m₁.symm.trans (((matchRule _ _ i).1.trans (and_iff_right c)).trans (timing _ i))
    exact (congrArg high u).to_iff.trans
      (m₂.trans (iff_of_eq (congrArg (fun r => tag r = i) u.symm)))
  have g' : gainFor z.2 i = gainFor m i := g
  refine ⟨h,p.2.2,r,t,u,paid,?_,?_⟩
  · rw [q,t,(earlier a).2.2.2]
  · rw [← g']
    exact paid.2.2.2.2.2

theorem fromOneCopy (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i)) :
    let z := copiedStart (cutAt m i)
    let k := w.append onset
    Executes step k x z ∧ stable z ∧ context89 z.2 1 = context89 z.2 0 ∧
    paidRun otherTwice z (delayed z) ∧
    leg C hr x k z.2 i ∧ leg C hr x (w.append (onset.append otherTwice)) (delayed z).2 i ∧
    (high z ↔ ¬ high (delayed z)) := by
  intro z k
  obtain ⟨p,h,eq,_⟩ := originOfPair (cutAt m i)
  obtain ⟨_,_,_,_,_,s,t,_⟩ := fork C hc hr a true
  obtain ⟨_,_,_,_,_,u,v,_⟩ := fork C hc hr a false
  have n : true = earlierSign x.1.2 ↔ ¬ false = earlierSign x.1.2 :=
    (show ∀ j : Bool, true = j ↔ ¬ false = j by decide) _
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,a,p.1⟩,h,eq,(companion z h).1,
    s,u,t.trans (n.trans (not_congr v.symm))⟩

end Seeker.Ancestry250
