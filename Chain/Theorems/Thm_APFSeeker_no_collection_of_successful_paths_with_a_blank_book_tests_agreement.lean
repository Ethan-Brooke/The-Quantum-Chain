/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_no_collection_of_successful_paths_with_a_blank_book_tests_agreement
title: No collection of successful paths ending before the first grid record can test the comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: No collection of successful paths ending before the first grid record can test the comparison. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_word_ending_with_a_blank_book_cannot_test_the_grid
import Theorems.Thm_APFSeeker_the_admitted_offer_keeps_the_spent_union_and_the_original_service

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

theorem repeatOffer {g : Ctx} (C : NNReal) (m : Memory) (i j : Bool)
    (v : Word Fr gTwo g) (a : offered C m i v)
    {z : St g} (r : Executes step v (arrive m i) z) (b : blank z) :
    offered C m j v ∧ ∃ t, Executes step v (arrive m j) t ∧ z.2 = t.2 ∧ blank t := by
  have e := (marks m i).trans (marks m j).symm
  obtain ⟨t,p,q,s⟩ := blankTransfer v e r b (incoming m j).1
  exact ⟨(admission C m j v).mpr ⟨⟨t,p⟩,((admission C m i v).mp a).2⟩,t,p,q,s⟩

/-- The target predicate can inspect the reached raw memory as well as the word.
It cannot inspect a field without a physical operation. -/
theorem noMenu (C : NNReal) (m : Memory)
    (P : ∀ g : Ctx, Word Fr gTwo g → St g → Prop)
    (memoryOnly : ∀ g v (x y : St g), x.2 = y.2 → P g v x → P g v y) :
    ¬ ∀ i : Bool, agrees (arrive m i) ↔
      ∃ (g : Ctx) (v : Word Fr gTwo g) (z : St g), offered C m i v ∧
        Executes step v (arrive m i) z ∧ blank z ∧ P g v z := by
  intro rule
  let b := savedBit m
  obtain ⟨g,v,z,a,r,s,h⟩ := (rule b).mp ((matchIff m b).mpr rfl)
  obtain ⟨a',t,u,k,l⟩ := repeatOffer C m b (!b) v a r s
  have eq := (matchIff m (!b)).mp ((rule (!b)).mpr
    ⟨g,v,t,a',u,l,memoryOnly g v z t k h⟩)
  exact (show ∀ v : Bool, v ≠ (!v) by decide) b eq

end Seeker.Gate258
