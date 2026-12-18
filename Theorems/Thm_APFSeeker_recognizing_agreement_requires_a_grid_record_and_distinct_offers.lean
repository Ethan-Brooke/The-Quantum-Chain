/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_recognizing_agreement_requires_a_grid_record_and_distinct_offers
title: Any sound recognition by word admission must record the grid and use distinct word choices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: Any sound recognition by word admission must record the grid and use distinct word choices. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_collection_of_successful_paths_with_a_blank_book_tests_agreement
import Theorems.Thm_APFSeeker_a_fixed_offer_accepting_both_matches_also_accepts_both_mismatches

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

/-- Soundness is tested on all the actual held pairs, with no restriction on
the length, final context or charge of the proposed word. -/
theorem mustWrite {g : Ctx} (C : NNReal) (d : D) (v : Word Fr gTwo g)
    (sound : ∀ (e : D) (i : Bool), offered C (canonical97 d e) i v →
      agrees (arrive (canonical97 d e) i))
    {e : D} {i : Bool} (a : offered C (canonical97 d e) i v) :
    (∃ k, (Sum.inl k : Rec gTwo) ∈ charge v) ∧
      (∀ t, Executes step v (arrive (canonical97 d e) i) t → ∃ k, t.1.1 k = true) ∧
      ∀ f : D, ¬ offered C (canonical97 d f) (!i) v := by
  have p := (matchIff _ _).mp (sound e i a)
  have other : ∀ f : D, ¬ offered C (canonical97 d f) (!i) v := by
    intro f b
    have y := crossOffer C d f e (!i) i v b a
    have q := (matchIff _ _).mp (sound e (!i) y)
    exact (show ∀ j : Bool, j ≠ (!j) by decide) i (p.symm.trans q)
  have record : ∃ k, (Sum.inl k : Rec gTwo) ∈ charge v := by
    by_contra absent
    obtain ⟨⟨z,r⟩,c⟩ := (admission C _ _ _).mp a
    have s := (marks (canonical97 d e) i).trans (marks (canonical97 d e) (!i)).symm
    obtain ⟨t,u,_⟩ := repeatWord v (fun k h => absent ⟨k,h⟩) s r
    exact other e ((admission C _ _ _).mpr ⟨⟨t,u⟩,c⟩)
  refine ⟨record,?_,other⟩
  intro t u
  obtain ⟨k,h⟩ := record
  exact ⟨k,(First224.bookLaw v u k).mpr (Or.inr h)⟩

/-- If a reading must be constant under the actual empty-charge delay,
it cannot coincide with the comparison on both cuts. -/
theorem changesUnderDelay (m : Memory) (R : Room → Prop)
    (fixed : ∀ x y, Executes step delay x y → charge delay = ∅ → (R x ↔ R y)) :
    ¬ ∀ i, R (arrive m i) ↔ agrees (arrive m i) := by
  intro rep
  obtain ⟨h,c,z⟩ := changes m
  have t := (rep true).symm.trans ((fixed _ _ h c).trans (rep false))
  have bad := t.symm.trans z
  have no : ¬ agrees (arrive m false) := fun v => bad.mp v v
  exact no (bad.mpr no)

end Seeker.Gate258
