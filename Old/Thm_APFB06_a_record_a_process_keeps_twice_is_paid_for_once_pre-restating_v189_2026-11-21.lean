/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_a_record_a_process_keeps_twice_is_paid_for_once
title: What the author's ruling that a record kept twice is paid for once says in the proposed form: the bill of a process depends only on which records it keeps; a part that keeps only records already kept adds nothing; a process that keeps one record, however often, bills epsilon
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 09:53 HST, "Yes", to this seat's question "is
 a record that a process keeps twice paid for once?" (this seat's record
 RULING_a_record_a_process_keeps_twice_is_paid_for_once_2026-11-20). This seat's
 Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes (pass 97), whose seventh sentence already
 counts each record once; that was this seat's choice (i) and is now ruled.
status: PROVED, each from the PROPOSED form as its one hypothesis. The form is this seat's proposal
 and not a declared form. Nothing here is from the eight declared inputs.
consumes_inputs: none in a declared form.
statement:
 - (words_that_keep_the_same_records_bill_the_same)
 - (a_first_part_that_keeps_only_records_kept_later_adds_nothing_to_the_bill)
 - (a_word_that_keeps_one_record_however_often_bills_epsilon)
not claimed: that the proposed form is faithful to the sentence. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes

set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

section

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)

/-- The bill of a process depends only on which records it keeps. -/
theorem words_that_keep_the_same_records_bill_the_same
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context)
    (v w : WordFrom Frag g)
    (hsame : keptByFragments keptFrag g v.2 = keptByFragments keptFrag g w.2) :
    calibration g (resource g v) = calibration g (resource g w) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, _, hbill, _⟩ := hall g
  apply NNReal.eq
  rw [hbill v, hbill w, hsame]

/-- A first part that keeps only records the rest of the word keeps adds nothing to the bill. -/
theorem a_first_part_that_keeps_only_records_kept_later_adds_nothing_to_the_bill
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) {k : Context}
    (f : Frag g g) (w : Word Frag g k)
    (hsub : keptFrag g g g f ⊆ keptByFragments keptFrag g w) :
    calibration g (resource g ⟨k, Word.cons f w⟩) = calibration g (resource g ⟨k, w⟩) := by
  apply words_that_keep_the_same_records_bill_the_same step resource calibration C D protocols J
    actualJoint keptFrag sufficient usesToRealize tested epsilon h g ⟨k, Word.cons f w⟩ ⟨k, w⟩
  show keptFrag g g g f ∪ keptByFragments keptFrag g w = keptByFragments keptFrag g w
  exact Finset.union_eq_right.mpr hsub

/-- A word that keeps one record, by however many of its parts, bills epsilon. -/
theorem a_word_that_keeps_one_record_however_often_bills_epsilon
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context)
    (w : WordFrom Frag g) (r : Record g) (hone : keptByFragments keptFrag g w.2 = {r}) :
    (calibration g (resource g w) : ℝ) = epsilon g := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, _, hbill, _⟩ := hall g
  rw [hbill w, hone, Finset.card_singleton, Nat.cast_one, mul_one]

end

end APFB06
