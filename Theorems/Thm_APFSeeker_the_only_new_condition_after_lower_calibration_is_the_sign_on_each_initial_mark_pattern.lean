/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_the_only_new_condition_after_lower_calibration_is_the_sign_on_each_initial_mark_pattern
title: Given one lower preparation the additional criterion is exactly a source sign for each mark pattern
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: Given one lower preparation the additional criterion is exactly a source sign for each mark pattern. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_native_preparation_is_possible_exactly_when_the_source_associates_one_field_to_each_mark_pattern
import Theorems.Thm_APFSeeker_one_and_the_same_earlier_room_permits_both_answers_whenever_it_permits_either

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

theorem oneMoreSign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {P : Room → Prop}
    {w : W} (a : ∀ x, P x → lowerRun C hr x w) :
    (∃ u, fitsAll C hr P (useWire u)) ↔ signDetermined P := by
  rw [← reduceToWire C hc hr P]
  refine ⟨fun ⟨_,t⟩ => markNecessity t,fun k => (uniform C hc hr P).mpr ⟨?_,?_⟩⟩
  · intro x hx
    exact (individual C hc hr x).mp ⟨w,a x hx⟩
  · intro x y hx hy b
    obtain ⟨_,_,p⟩ := a x hx
    obtain ⟨_,_,q⟩ := a y hy
    exact equalPast p.1 q.1 b (k x y hx hy b)

theorem bothOrders (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (x : Room) (h : possible x) (answer : Bool) :
    ∃ w m i, leg C hr x w m i ∧
      (saved (localRing (cutAt m i)) = earlierSign x.1.2 ↔ answer = true) ∧
      (high (cutAt m i) ↔ answer = true) := by
  obtain ⟨_,_,_,l⟩ := (individual C hc hr x).mpr h
  obtain ⟨_,_,_,_,_,sa,sb,ha,hb,ea,eb,la,lb,_⟩ := swapped C hc hr l.1
  by_cases eq : earlierSign x.1.2 = answer
  · refine ⟨_,_,_,la,?_,?_⟩
    · rw [← ea,sa,eq,eq_comm]
    · rw [← ea,ha,eq]
  · refine ⟨_,_,_,lb,?_,?_⟩
    · rw [← eb,sb,eq_comm]
      exact (show ∀ a b : Bool, a ≠ b → (a = false ↔ b = true) by decide) _ _ eq
    · rw [← eb,hb]
      exact (show ∀ a b : Bool, a ≠ b → (a = false ↔ b = true) by decide) _ _ eq

theorem universalOrigin (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (P : Room → Prop) :
    (∀ x, P x → ∀ w m i, leg C hr x w m i →
      saved (localRing (cutAt m i)) = earlierSign x.1.2) ↔
    ¬ ∃ x, P x ∧ possible x := by
  constructor
  · rintro all ⟨x,hx,h⟩
    obtain ⟨w,m,i,e,b,_⟩ := bothOrders C hc hr x h false
    exact Bool.false_ne_true (b.mp (all x hx w m i e))
  · intro empty x hx w m i h
    exact False.elim (empty ⟨x,hx,origin h.1⟩)

end Seeker.Origins253
