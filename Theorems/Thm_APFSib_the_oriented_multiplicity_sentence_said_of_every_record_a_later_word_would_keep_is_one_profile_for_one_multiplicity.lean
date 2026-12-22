/-
name: APFSib_the_oriented_multiplicity_sentence_said_of_every_record_a_later_word_would_keep_is_one_profile_for_one_multiplicity
title: The oriented multiplicity sentence, said of every record a later word would keep, is one profile for one multiplicity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Where a record can still be made after a word that keeps none: equal multiplicities give equal answers to every
    record-keeping word exactly when they give one continuation profile.
 2. So in the original one world, in every context and at every capacity.
note: So call 7 leaves the family ends only by widening that sentence. No such widening is ruled. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_contexts_sorted_by_their_kept_marks_give_the_fields_end_and_where_a_record_can_still_be_made_objects_no_record_tells_apart_are_one
import Definitions.Def_APFBuilder_ContextsSortedByTheirKeptMarksAndARecordThatCanStillBeMade

set_option autoImplicit false

namespace APFSib.Call7Scope

open APFPaper1.Continuation Builder.CallsAsReadings584

universe u

variable {Context : Type*} {Raw : Context → Type*} {Frag : Context → Context → Type*} {Rec : Context → Type*}

variable [∀ g, DecidableEq (Rec g)]

/-- **1.** The wide sentence is one profile for one multiplicity, whatever the multiplicity `om` is. -/
theorem the_wide_sentence_is_one_profile_for_one_multiplicity
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (calibration : (g : Context) → Finset (Rec g) → NNReal) (C : Context → NNReal) (g : Context)
    (hM : ARecordCanStillBeMade step keptFrag calibration C g) {M : Type*} (om : Raw g → M) :
    (∀ x y, om x = om y → ∀ w : WordFrom Frag g, keptByFragments keptFrag g w.2 ≠ ∅ →
      (Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g x w ↔
        Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g y w)) ↔
    ∀ x y, om x = om y → Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g x =
      Cont step (fun g w => keptByFragments keptFrag g w.2) calibration C g y :=
  ⟨fun h x y e => alike_to_every_record_keeping_word_is_one_profile step keptFrag calibration C g hM x y (h x y e),
    fun h x y e w _ => by rw [h x y e]⟩

open APFOne in
/-- **2.** In the original one world, at every context and capacity. -/
theorem in_the_one_world (C : NNReal) (g : Ctx) {M : Type*} (om : St g → M) :
    (∀ x y, om x = om y → ∀ w : WordFrom Fr g, resource g w ≠ ∅ →
      (Cont step resource calibration (cap C) g x w ↔ Cont step resource calibration (cap C) g y w)) ↔
    ∀ x y, om x = om y → Cont step resource calibration (cap C) g x = Cont step resource calibration (cap C) g y :=
  the_wide_sentence_is_one_profile_for_one_multiplicity (Rec := Rec) step keptFrag calibration (cap C) g
    (in_the_one_world_a_record_can_still_be_made C g) om

end APFSib.Call7Scope
