/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_a_common_amplitude_or_an_unrestricted_remainder_does_not_make_the_corner_sign_observable
title: On any delivered signed pair the same trial has a partner with the opposite sign at the same full price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: On any delivered signed pair the same trial has a partner with the opposite sign at the same full price. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_sign_at_a_single_corner_is_reversed_even_when_all_other_sites_are_free
import Theorems.Thm_APFSeeker_the_original_writer_and_complete_task_are_preserved_on_the_partner_history
import Theorems.Thm_APFSeeker_the_earlier_raw_field_sets_the_delay_while_neither_original_observations_nor_service_force_it

set_option autoImplicit false

namespace Seeker.Origin248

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

/-- The preparation, the rest of the prewrite word and the original
service all transfer together. The task, the designated carrier and the
entire ledger are transported. The remainder of the field may change. -/
theorem transfer {C : NNReal} {hr : Respects C} {x s z : Room}
    {w v : Word Fr gTwo gTwo} {spent : Finset (Rec gTwo)} {n : NNReal}
    (h : delivered C hr x s z w v spent n) (d : ℤ) :
    ∃ e f, delivered C hr (partner d x) (partner e s) (partner f z) w v spent n := by
  obtain ⟨a,b,own,pr,id,hit,p,H⟩ := h
  obtain ⟨e,A⟩ := forward d w a
  obtain ⟨f,B⟩ := forward e v b
  obtain ⟨next,k,eq⟩ := sameWriter f hit
  have u := (executes_append step v Coupling.trial _ _).mpr ⟨_,B,next.2.1.1⟩
  have whole := (executes_append step w _ _ _).mpr ⟨_,A,u⟩
  rw [eq] at whole
  refine ⟨e,f,A,B,own,pr,id,next,?_,?_⟩
  · rw [← (allAnswers d x).2.2.1 C]
    exact p
  · rw [eq]
    exact sameLedger d k H whole

/-- A single signed pair anywhere at the designated cut suffices.
There is no unit, finite support or empty book condition in this result. -/
theorem anyRemainder {C : NNReal} {hr : Respects C} {x s z : Room}
    {w v : Word Fr gTwo gTwo} {spent : Finset (Rec gTwo)} {n : NNReal}
    (h : delivered C hr x s z w v spent n)
    (p q : V3) (i : Bool) (b : signedPair (s.1.2 p q) i) :
    ∃ y t u, alike x y ∧ alike s t ∧ alike z u ∧
      delivered C hr y t u w v spent n ∧
      tag t = tag s ∧ signedPair (t.1.2 p q) (!i) ∧ ¬ signedPair (t.1.2 p q) i := by
  obtain ⟨e,f,h'⟩ := transfer h 0
  have flip : signedPair ((partner e s).1.2 p q) (!i) :=
    pairFlip _ (Source242.stripe e p q) i b
  refine ⟨_,_,_,allAnswers 0 x,allAnswers e s,allAnswers f z,h',markFixed e s,flip,?_⟩
  intro k
  have bad := pairUnique _ _ _ flip k
  cases i <;> contradiction

/-- Application to every actual preparation of the old packets. -/
theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} {w : Word Fr gTwo gTwo}
    (a : Executes step w x (entrance m i)) :
    ∃ v, delivered C hr x (entrance m i) (launch (factors i i)) w v keys 3 ∧
      ∃ y t u, alike x y ∧ alike (entrance m i) t ∧ alike (launch (factors i i)) u ∧
        delivered C hr y t u w v keys 3 ∧ tag t = tag (entrance m i) ∧
        signedPair (t.1.2 site bottom) (!i) ∧ ¬ signedPair (t.1.2 site bottom) i := by
  let v := sample.append (reset.append (FieldLap130.lap false))
  obtain ⟨_,_,_,z,p,_,q,_,_,_,c,_⟩ := named247 C hc hr m i
  have e : Executes step sample (entrance m i) z :=
    (executes_append step _ _ _ _).mpr ⟨_,p,q⟩
  obtain ⟨_,_,_,o,j,l,r,b,h⟩ := fullTrial C hc hr w a
  have eq : served = v.append Coupling.trial := by
    simp only [v,served,closeWord,Word.append_assoc]
  rw [eq] at b h
  have t : delivered C hr x (entrance m i) (launch (factors i i)) w v keys 3 :=
    ⟨a,(executes_append step _ _ _ _).mpr ⟨_,e,c⟩,o,j,l,r,b,h⟩
  have bit : signedPair ((entrance m i).1.2 site bottom) i := by
    change signedPair (inlet (factors i i) site bottom) i
    cases i <;> unfold signedPair <;> decide +kernel
  exact ⟨v,t,anyRemainder t site bottom i bit⟩

end Seeker.Origin248
