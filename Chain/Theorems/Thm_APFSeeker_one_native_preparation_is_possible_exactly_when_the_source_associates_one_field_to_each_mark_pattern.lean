/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_one_native_preparation_is_possible_exactly_when_the_source_associates_one_field_to_each_mark_pattern
title: Exact criterion on an arbitrary source domain under full B06 service and whole price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: Exact criterion on an arbitrary source domain under full B06 service and whole price. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_common_preparation_recovering_both_rows_requires_the_earlier_field_to_factor_through_the_marks
import Theorems.Thm_APFSeeker_the_incoming_field_on_a_source_domain_can_be_matched_by_one_original_wire

set_option autoImplicit false

namespace Seeker.Origins253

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

theorem uniform (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (P : Room → Prop) :
    (∃ w, fitsAll C hr P w) ↔ (∀ x, P x → possible x) ∧ singleValued P := by
  constructor
  · rintro ⟨_,t⟩
    exact necessary t
  · rintro ⟨h,k⟩
    obtain ⟨g,q⟩ := classify h k
    obtain ⟨u,t⟩ := oneWire C hc hr g
    exact ⟨useWire u,fun x a => t x (h x a).1 (q x a)⟩

theorem reduceToWire (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (P : Room → Prop) :
    (∃ w, fitsAll C hr P w) ↔ ∃ u, fitsAll C hr P (useWire u) := by
  refine ⟨fun e => ?_,fun ⟨u,t⟩ => ⟨_,t⟩⟩
  obtain ⟨h,k⟩ := (uniform C hc hr P).mp e
  obtain ⟨g,q⟩ := classify h k
  obtain ⟨u,t⟩ := oneWire C hc hr g
  exact ⟨u,fun x a => t x (h x a).1 (q x a)⟩

theorem individual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room) :
    (∃ w, lowerRun C hr x w) ↔ possible x := by
  constructor
  · rintro ⟨_,_,_,t⟩
    exact origin t.1
  · rintro ⟨blank,p,h⟩
    obtain ⟨u,t⟩ := oneWire C hc hr (fun _ => p)
    obtain ⟨m,i,e,_⟩ := t x blank h
    exact ⟨useWire u,m,i,e⟩

theorem sourceForm (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (P : Room → Prop) :
    (∃ w, fitsAll C hr P w) ↔
    ∃ g : Bits → Label, ∀ x, P x → (∀ r, x.1.1 r = false) ∧ x.1.2 = feed (g (bits x.2)) := by
  constructor
  · intro t
    obtain ⟨h,k⟩ := (uniform C hc hr P).mp t
    obtain ⟨g,q⟩ := classify h k
    exact ⟨g,fun x a => ⟨(h x a).1,q x a⟩⟩
  · rintro ⟨g,q⟩
    obtain ⟨u,t⟩ := oneWire C hc hr g
    exact ⟨useWire u,fun x a => t x (q x a).1 (q x a).2⟩

end Seeker.Origins253
