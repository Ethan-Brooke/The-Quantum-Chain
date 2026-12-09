/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB06_sentence_eleven_read_narrow_off_the_history_follows_from_the_wide_and_the_two_narrowed_forms_follow_one_from_the_other
title: Sentence 11 read narrow off the history follows from the wide sentence; each proposed form of B06 gives its narrowed form; and the narrowed form with the bill on processes gives the narrowed pass-96 form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The definition node APFB06_SentenceElevenReadNarrowOffTheHistory. The theorem
 the_bill_on_processes_gives_the_form_on_words of Thm_APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives,
 whose proof is taken over here for the narrowed forms. The author, 2026-11-28 17:51 Pacific (call C). This seat's
 CORRECTION of 17:40 on call 55.
status: PROVED of SUPPLIED data. Every theorem is for any data of the stated types.
statement: in words.
 1. wide_gives_narrow: the wide sentence gives the narrow one, for any history before.
 2. the_bill_on_processes_gives_its_narrow_form, the_form_on_words_gives_its_narrow_form: each proposed form gives
    its narrowed form.
 3. the_narrow_bill_on_processes_gives_the_narrow_form_on_words: narrowed together, the form with the bill said of
    processes still gives the pass-96 form, by the same proof as before. So the line that each draft follows from the
    next holds for the narrowed drafts.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_SentenceElevenReadNarrowOffTheHistory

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

/-- 1. The wide sentence gives the narrow one. -/
theorem wide_gives_narrow
    (h : SentenceElevenWide step resource calibration C D keptFrag) :
    SentenceElevenNarrow step resource calibration C D protocols keptFrag sufficient := by
  intro g _ W _ x y _ hk hW t _
  exact h g W x y hk hW t.1 t.2

/-- 2. The form with the bill on processes gives its narrowed form. -/
theorem the_bill_on_processes_gives_its_narrow_form
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_proposed_bill_on_processes_narrow step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon := by
  obtain ⟨hocc, hall, h11⟩ := h
  exact ⟨hocc, hall, wide_gives_narrow step resource calibration C D protocols keptFrag sufficient h11⟩

/-- 2'. The pass-96 form gives its narrowed form. -/
theorem the_form_on_words_gives_its_narrow_form
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20261118_proposed_on_words_narrow step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon := by
  obtain ⟨h1, h10, h11⟩ := h
  exact ⟨h1, h10, wide_gives_narrow step resource calibration C D protocols keptFrag sufficient h11⟩

/-- 3. Narrowed together, the one still gives the other, by the same proof. -/
theorem the_narrow_bill_on_processes_gives_the_narrow_form_on_words
    (h : AmendedB06_proposed_bill_on_processes_narrow step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20261118_proposed_on_words_narrow step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon := by
  obtain ⟨hocc, hall, h11⟩ := h
  refine ⟨⟨hocc, fun g => ?_⟩, ?_, h11⟩
  · obtain ⟨h5, h6, heps, hbill, h8⟩ := hall g
    exact ⟨h5, h6, ⟨heps, fun p => keptByFragments keptFrag g p.val.2,
      ⟨fun _ => rfl, fun p => hbill p.val⟩⟩, h8⟩
  · intro g w hk
    obtain ⟨_, _, _, hbill, _⟩ := hall g
    have h0 : (calibration g (resource g w) : ℝ) = 0 := by
      rw [hbill w, hk, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact NNReal.coe_eq_zero.mp h0

end

end APFB06
