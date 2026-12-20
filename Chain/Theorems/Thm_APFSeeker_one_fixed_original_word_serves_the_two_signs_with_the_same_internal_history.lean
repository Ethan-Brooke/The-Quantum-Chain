/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_one_fixed_original_word_serves_the_two_signs_with_the_same_internal_history
title: The source test and controlled execution retain the original full service and whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: The source test and controlled execution retain the original full service and whole bill. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_decision_from_the_internal_reference_and_the_first_row_determines_the_incoming_sign
import Theorems.Thm_APFSeeker_the_earlier_heading_is_read_again_by_three_further_knocks_under_the_same_bill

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

/-- The bit is available as a coordinate in the field. It need not be
available as an admitted test. The quantifiers allow any earlier arrival. -/
theorem named252 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (e : Executes step w x (cutAt m i)) :
    let s := cutAt m i
    let f := localRing s
    let b := nextBit (startRow s)
    let p := packetAt (gainFor m i) i
    beforeKnock f = firstOf (captured s).2 ∧ partnerOf f = secondOf (startRow s).2 ∧
    unturned f = reverseD (current f) ∧ reading (startRow s) 1 = unturned f ∧
    inferredTable f = table s ∧ signedBy f b = earlierSign x.1.2 ∧
    fitted f b = p ∧ (high s ↔ saved f = signedBy f b) ∧
    leg C hr x w m i ∧
    history C hr x (w.append service) (ready (launch p)) keys 3 := by
  intro s f b p
  obtain ⟨a,_,t⟩ := earlierRing s
  obtain ⟨_,r,_,u,_⟩ := contactReadings s
  obtain ⟨_,_,_,_,v,_⟩ := sampleValues s
  obtain ⟨j,k,_,l⟩ := decode (low m i)
  have paid := priced C hc hr e
  exact ⟨a,t,r,u,v.symm,j.trans (earlier e).2.2.2.symm,k,l,paid,paid.2.2.2.2.2⟩

theorem twoTrials (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) :
    let x := cutAt m i
    let y := cutAt m (!i)
    localRing x = localRing y ∧
    ((startRow x).1.2 site bottom).1 = ((startRow y).1.2 site bottom).1 ∧
    (startRow x).2 = (startRow y).2 ∧ table x = table y ∧
    nextBit (startRow x) ≠ nextBit (startRow y) ∧
    (∀ K, InClass K gTwo (startRow x) = InClass K gTwo (startRow y)) ∧
    (high x ↔ ¬ high y) ∧
    leg C hr x (.nil gTwo) m i ∧ leg C hr y (.nil gTwo) m (!i) := by
  intro x y
  obtain ⟨_,a,t,g,_⟩ := originalPair C hc hr m i
  obtain ⟨f,q,n,_,k⟩ := sameRaw m i
  exact ⟨f,a,q,t,n,k,g,priced C hc hr rfl,priced C hc hr rfl⟩

theorem noLocalDecision (m : Memory)
    (F : Room → Bool)
    (only : ∀ s t : Room, s.2 = t.2 → (s.1.2 site bottom).1 = (t.1.2 site bottom).1 →
      (∀ K, InClass K gTwo s = InClass K gTwo t) → F s = F t)
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ¬ ∀ i : Bool, F (startRow (cutAt m i)) = i := by
  intro test
  obtain ⟨_,a,q,_,_,k,_⟩ := twoTrials C hc hr m true
  exact Bool.noConfusion ((test true).symm.trans
    ((only _ _ q a k).trans (test false)))

theorem noWordAtContact (m : Memory) (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {d : Ctx} (w : Word Fr gTwo d) (K : NNReal) :
    ¬ ∀ i : Bool, InClass K gTwo (startRow (cutAt m i)) ⟨d,w⟩ ↔ high (cutAt m i) := by
  intro test
  obtain ⟨_,_,_,_,_,k,v,_⟩ := twoTrials C hc hr m true
  have e := (test true).symm.trans
    ((congrFun (k K) ⟨d,w⟩).to_iff.trans (test false))
  have bad := e.symm.trans v
  exact iff_not_self bad

end Seeker.Reference252
