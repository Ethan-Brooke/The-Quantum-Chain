/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_a_fixed_offer_accepting_both_matches_also_accepts_both_mismatches
title: A single fixed offer at any capacity cannot recognize precisely the two matches
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: A single fixed offer at any capacity cannot recognize precisely the two matches. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_admitted_offer_keeps_the_spent_union_and_the_original_service
import Theorems.Thm_APFSeeker_the_crossed_inputs_are_reached_by_the_original_preparations

set_option autoImplicit false

namespace Seeker.Gate258

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256

theorem crossOffer {g : Ctx} (C : NNReal) (d e f : D) (i j : Bool)
    (v : Word Fr gTwo g)
    (a : offered C (canonical97 d e) i v) (b : offered C (canonical97 d f) j v) :
    offered C (canonical97 d f) i v := by
  obtain ⟨⟨x,r⟩,c⟩ := (admission C _ _ _).mp a
  obtain ⟨⟨y,s⟩,_⟩ := (admission C _ _ _).mp b
  have h := mixWord v r s
  rw [crossed] at h
  exact (admission C _ _ _).mpr ⟨⟨_,h⟩,c⟩

theorem corners {g : Ctx} (C : NNReal) (d : D) (v : Word Fr gTwo g)
    (a : offered C (canonical97 d d) true v)
    (b : offered C (canonical97 d (rev d)) false v) :
    offered C (canonical97 d d) false v ∧ offered C (canonical97 d (rev d)) true v :=
  ⟨crossOffer C d (rev d) d false true v b a,crossOffer C d d (rev d) true false v a b⟩

theorem noSingle {g : Ctx} (C : NNReal) (d : D) (v : Word Fr gTwo g) :
    ¬ ∀ (e : D) (i : Bool), agrees (arrive (canonical97 d e) i) ↔
      offered C (canonical97 d e) i v := by
  intro test
  have p : savedBit (canonical97 d d) = true := by simp [onMarks]
  have q : savedBit (canonical97 d (rev d)) = false := by
    rw [onMarks]
    exact (show ∀ a : Bool, (a == !a) = false by decide) d.1
  have a := (test d true).mp ((matchIff _ _).mpr p)
  have b := (test (rev d) false).mp ((matchIff _ _).mpr q)
  have wrong := (test d false).mpr (corners C d v a b).1
  exact (show true ≠ false by decide) (p.symm.trans ((matchIff _ _).mp wrong))

end Seeker.Gate258
