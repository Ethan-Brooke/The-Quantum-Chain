/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_no_nonempty_source_admitted_by_these_observations_can_force_the_sign
title: No nonempty source closed under these observations can fix the relative sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: No nonempty source closed under these observations can fix the relative sign. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_even_the_whole_mark_and_book_history_agrees_after_any_common_execution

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

theorem noSelection (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (P : Room → Prop) (a : installed P) (used : ∃ x, P x)
    (closed : ∀ x y : Room, P x → stable y → (∃ i, y = cutAt y.2 i) →
      x.2 = y.2 → observable x y → (∀ K, Return.cls K x = Return.cls K y) → P y) :
    ¬ signDetermined P ∧ ¬ (∃ t, selects C hr P t) ∧ ¬ (∃ w, fitsAll C hr P w) := by
  obtain ⟨x,hx⟩ := used
  obtain ⟨s,i,q⟩ := a x hx
  obtain ⟨y,g,b,e,k,p,n,_⟩ := otherSource C hc hr s q
  have hy := closed x y hx g ⟨_,b⟩ e k p
  have u : ¬ signDetermined P := fun r => n (r x y hx hy (congrArg bits e))
  exact ⟨u,mt (named254 C hc hr P a).2.1.mp u,fun ⟨_,v⟩ => u (markNecessity v)⟩

theorem noSourceDecoder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (F : Room → Bool)
    (f : ∀ x y : Room, x.2 = y.2 → (∀ K, Return.cls K x = Return.cls K y) → F x = F y) :
    ¬ ∀ x : Room, stable x → (∃ i, x = cutAt x.2 i) → F x = earlierSign x.1.2 := by
  intro read
  let m := canonical97 (false,false) (false,false)
  let x := cutAt m true
  have a : stable x := canonicalHeld _ _ true
  have p : x = cutAt x.2 true := selfCut _ _
  obtain ⟨y,b,q,e,_,k,n,_⟩ := otherSource C hc hr a p
  exact n ((read x a ⟨_,p⟩).symm.trans ((f x y e k).trans (read y b ⟨_,q⟩)))

end Seeker.Source254
