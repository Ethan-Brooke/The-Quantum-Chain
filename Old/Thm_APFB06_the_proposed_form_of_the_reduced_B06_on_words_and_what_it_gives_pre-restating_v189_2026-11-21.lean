/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_the_proposed_form_of_the_reduced_B06_on_words_and_what_it_gives
title: What the proposed form of all eleven sentences of the reduced B06 gives: the form for sentences 1 to 9, the join of protocol keeping and word keeping, the pull-back seat's forms of the two sentences on processes, and that the empty word bills nothing and can follow every state
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the header of Def_APF_B06_DeclaredInput_r2_proposed_on_words lists. The
 pull-back seat's Def_APFB06_FreeOnWords (FreeOnWords, MaintainedIsKeptByFragments) and
 Def_APFPaper5_K2_RecordedSideStill (RecordedSideStill, NoFreeGain), bytes unchanged, imported.
status: PROVED, each from the PROPOSED form as its one hypothesis, save the join, which holds by the
 way the form is written. The form is this seat's proposal and not a declared form. Nothing here is
 from the eight declared inputs.
consumes_inputs: none in a declared form.
statement:
 - (the_form_on_words_gives_the_form_for_sentences_1_to_9)
 - (in_the_form_on_words_a_protocol_maintains_what_its_fragments_keep) the pull-back seat's
   MaintainedIsKeptByFragments, by construction.
 - (the_form_on_words_gives_free_on_words) its FreeOnWords.
 - (the_form_on_words_gives_the_recorded_side_still, the_form_on_words_gives_no_free_gain) its
   RecordedSideStill and NoFreeGain, with a distinction read on a raw state through the state's
   physical object, for any listing of tasks.
 - (the_form_on_words_gives_that_the_empty_word_bills_nothing,
   the_form_on_words_gives_that_the_empty_word_can_follow_every_state)
not claimed: that the proposed form is faithful to the sentences; anything about a word that keeps a
 record. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_on_words
import Definitions.Def_APFPaper5_K2_RecordedSideStill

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

/-- The form on words gives the form for sentences 1 to 9, read on words. -/
theorem the_form_on_words_gives_the_form_for_sentences_1_to_9
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20261118_proposed (Cont step resource calibration C) D protocols J
      (fun g p => resource g p.val) calibration C actualJoint
      (fun g p => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize tested epsilon :=
  h.1

/-- In the form on words a protocol maintains what its fragments keep, by the way it is written. -/
theorem in_the_form_on_words_a_protocol_maintains_what_its_fragments_keep :
    MaintainedIsKeptByFragments protocols
      (fun g p => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g))) keptFrag :=
  fun _ _ => rfl

/-- Sentence 10 in the pull-back seat's form: every word that keeps no record bills nothing. -/
theorem the_form_on_words_gives_free_on_words
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    FreeOnWords resource calibration keptFrag :=
  h.2.1

/-- Sentence 11 in the pull-back seat's form, for any listing of tasks: the recorded side is
still. A task is read on a raw state through the state's physical object. -/
theorem the_form_on_words_gives_the_recorded_side_still
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon)
    (listed : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g))) :
    APFPaper5.K2.RecordedSideStill step keptFrag
      (fun g (t : Task (Cont step resource calibration C g) (D g)) (x : Raw g) =>
        t.val (APFB01.physicalClass (Cont step resource calibration C g) x)) listed := by
  intro g W x y d hk hex _
  exact h.2.2 g W x y hk hex d.val d.property

/-- No side is gained for nothing, in the pull-back seat's form, for any listing of tasks. -/
theorem the_form_on_words_gives_no_free_gain
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon)
    (listed : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g))) :
    APFPaper5.K2.NoFreeGain step keptFrag
      (fun g (t : Task (Cont step resource calibration C g) (D g)) (x : Raw g) =>
        t.val (APFB01.physicalClass (Cont step resource calibration C g) x)) listed := by
  intro g W x y d hk hex _ hx
  have e : d.val (APFB01.physicalClass (Cont step resource calibration C g) y) =
      d.val (APFB01.physicalClass (Cont step resource calibration C g) x) :=
    h.2.2 g W x y hk hex d.val d.property
  show d.val (APFB01.physicalClass (Cont step resource calibration C g) y) = false
  rw [e]
  exact hx

/-- The empty word of a context bills nothing. -/
theorem the_form_on_words_gives_that_the_empty_word_bills_nothing
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) :
    calibration g (resource g (nullWord g)) = 0 :=
  h.2.1 g (nullWord g) rfl

/-- The empty word of a context is a continuation from every raw state of the context. -/
theorem the_form_on_words_gives_that_the_empty_word_can_follow_every_state
    (h : AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) (x : Raw g) :
    Cont step resource calibration C g x (nullWord g) := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rw [the_form_on_words_gives_that_the_empty_word_bills_nothing step resource calibration C D
    protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon h g]
  exact zero_le

end

end APFB06
