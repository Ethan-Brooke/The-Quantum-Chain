/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives
title: What the reduced B06 gives once its seventh sentence is said of every process: the form of pass 96 and with it sentence 10; the floor on every word that keeps a record; an initial segment never bills more, so prefix restriction holds and the whole-word class is the hereditary class; a word done twice bills as done once; a word followed by another never bills more than the two bills added
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the header of Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
 lists. Thm_APFPaper1_Cont_prefix_restriction, in this tree (the statements of cont_prefix and
 contHereditary_iff_cont), imported. The pull-back seat's Def_APFPaper1_NarrowFloorOnWords
 (MakingARecordCostsTheFloor), bytes unchanged, imported. Its
 Thm_APFPaper1_Cont_prefix_from_sum_and_keep (pass of 2026-11-14) was read: it proves the same two
 facts on prefixes from the reading SUM with a cost for each record and a clause on keeping; it is
 not imported, the proofs here being direct for keeping fragment by fragment.
status: PROVED, each from the PROPOSED form as its one hypothesis, save the two lemmas on what a word
 keeps, which have no hypothesis. The form is this seat's proposal and not a declared form. Nothing
 here is from the eight declared inputs.
consumes_inputs: none in a declared form.
statement:
 - (what_a_joined_word_keeps, an_initial_segment_keeps_nothing_the_whole_word_does_not) keeping
   fragment by fragment, with no hypothesis.
 - (the_bill_on_processes_gives_the_form_on_words, the_bill_on_processes_gives_sentence_10) the form
   of pass 96 follows, and with it "A process that keeps no record costs nothing".
 - (a_word_that_keeps_a_record_bills_at_least_epsilon,
   the_bill_on_processes_gives_the_narrow_floor_on_words) the floor, of every word; and the pull-back
   seat's MakingARecordCostsTheFloor.
 - (an_initial_segment_never_bills_more, an_initial_segment_of_a_continuation_is_a_continuation,
   the_whole_word_class_is_the_hereditary_class) the Supplement's C3 for the whole-word class.
 - (a_word_done_twice_bills_as_done_once)
 - (a_word_followed_by_another_never_bills_more_than_the_two_bills_added) in one ledger.
not claimed: that the proposed form is faithful to the sentence; that the form of pass 96 does not
 already give these (not typed either way); contiguous-subword heredity, which also needs a clause on
 capacities. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Definitions.Def_APFPaper1_NarrowFloorOnWords
import Theorems.Thm_APFPaper1_Cont_prefix_restriction

set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

section keeping

variable {Context : Type*} {Frag : Context → Context → Type*} {Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]

/-- What a joined word keeps: what its first part keeps together with what its second part keeps. -/
theorem what_a_joined_word_keeps (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (g : Context) : ∀ {a b c : Context} (v : Word Frag a b) (u : Word Frag b c),
      keptByFragments keptFrag g (v.append u) =
        keptByFragments keptFrag g v ∪ keptByFragments keptFrag g u
  | _, _, _, Word.nil _, u => by
      show keptByFragments keptFrag g u = ∅ ∪ keptByFragments keptFrag g u
      rw [Finset.empty_union]
  | _, _, _, Word.cons f v', u => by
      show keptFrag g _ _ f ∪ keptByFragments keptFrag g (v'.append u) =
        (keptFrag g _ _ f ∪ keptByFragments keptFrag g v') ∪ keptByFragments keptFrag g u
      rw [what_a_joined_word_keeps keptFrag g v' u, Finset.union_assoc]

/-- An initial segment keeps nothing the whole word does not keep. -/
theorem an_initial_segment_keeps_nothing_the_whole_word_does_not
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g)) (g : Context)
    (v w : WordFrom Frag g) (hpre : IsPrefix v w) :
    keptByFragments keptFrag g v.2 ⊆ keptByFragments keptFrag g w.2 := by
  obtain ⟨u, hu⟩ := hpre
  rw [hu, what_a_joined_word_keeps keptFrag g v.2 u]
  exact Finset.subset_union_left

end keeping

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

/-- With the bill said of every process, the form of pass 96 follows. -/
theorem the_bill_on_processes_gives_the_form_on_words
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20261118_proposed_on_words step resource calibration C D protocols J actualJoint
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

/-- Sentence 10 follows: every word that keeps no record bills nothing. -/
theorem the_bill_on_processes_gives_sentence_10
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    FreeOnWords resource calibration keptFrag :=
  (the_bill_on_processes_gives_the_form_on_words step resource calibration C D protocols J
    actualJoint keptFrag sufficient usesToRealize tested epsilon h).2.1

/-- Every word that keeps a record bills at least epsilon. -/
theorem a_word_that_keeps_a_record_bills_at_least_epsilon
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context)
    (w : WordFrom Frag g) (hk : keptByFragments keptFrag g w.2 ≠ ∅) :
    epsilon g ≤ (calibration g (resource g w) : ℝ) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, heps, hbill, _⟩ := hall g
  rw [hbill w]
  have hn : 1 ≤ (keptByFragments keptFrag g w.2).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hk)
  have hc : (1 : ℝ) ≤ ((keptByFragments keptFrag g w.2).card : ℝ) := Nat.one_le_cast.mpr hn
  calc epsilon g = epsilon g * 1 := (mul_one _).symm
    _ ≤ epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ) :=
      mul_le_mul_of_nonneg_left hc heps.le

/-- The pull-back seat's narrow floor on words, typed by records, follows. -/
theorem the_bill_on_processes_gives_the_narrow_floor_on_words
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    APFPaper1.NarrowOnWords.MakingARecordCostsTheFloor resource calibration keptFrag
      (fun g => (epsilon g).toNNReal) := by
  refine ⟨fun g => Real.toNNReal_pos.mpr (h.2.1 g).2.2.1, fun g W hk => ?_⟩
  exact Real.toNNReal_le_iff_le_coe.mpr
    (a_word_that_keeps_a_record_bills_at_least_epsilon step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon h g ⟨g, W⟩ hk)

/-- An initial segment of a word never bills more than the word. -/
theorem an_initial_segment_never_bills_more
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    PrefixMonotone resource calibration := by
  obtain ⟨_, hall, _⟩ := h
  intro g v w hpre
  obtain ⟨_, _, heps, hbill, _⟩ := hall g
  have hsub := an_initial_segment_keeps_nothing_the_whole_word_does_not keptFrag g v w hpre
  have hc : ((keptByFragments keptFrag g v.2).card : ℝ) ≤
      ((keptByFragments keptFrag g w.2).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hr : (calibration g (resource g v) : ℝ) ≤ (calibration g (resource g w) : ℝ) := by
    rw [hbill v, hbill w]
    exact mul_le_mul_of_nonneg_left hc heps.le
  exact NNReal.coe_le_coe.mp hr

/-- The Supplement's C3 for the whole-word class: an initial segment of a continuation is a
continuation. -/
theorem an_initial_segment_of_a_continuation_is_a_continuation
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) (x : Raw g)
    (v w : WordFrom Frag g) (hpre : IsPrefix v w) (hw : Cont step resource calibration C g x w) :
    Cont step resource calibration C g x v :=
  cont_prefix step resource calibration C
    (an_initial_segment_never_bills_more step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon h) g x v w hpre hw

/-- The whole-word class is the hereditary class. -/
theorem the_whole_word_class_is_the_hereditary_class
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) (x : Raw g)
    (w : WordFrom Frag g) :
    ContHereditary step resource calibration C g x w ↔ Cont step resource calibration C g x w :=
  contHereditary_iff_cont step resource calibration C
    (an_initial_segment_never_bills_more step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon h) g x w

/-- A word that begins and ends in a context, done twice, bills as done once. -/
theorem a_word_done_twice_bills_as_done_once
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context)
    (W : Word Frag g g) :
    calibration g (resource g ⟨g, W.append W⟩) = calibration g (resource g ⟨g, W⟩) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, _, hbill, _⟩ := hall g
  apply NNReal.eq
  rw [hbill ⟨g, W.append W⟩, hbill ⟨g, W⟩]
  show epsilon g * ((keptByFragments keptFrag g (W.append W)).card : ℝ) =
    epsilon g * ((keptByFragments keptFrag g W).card : ℝ)
  rw [what_a_joined_word_keeps keptFrag g W W, Finset.union_self]

/-- In one ledger, a word followed by another never bills more than the two bills added. -/
theorem a_word_followed_by_another_never_bills_more_than_the_two_bills_added
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) {k : Context}
    (v : Word Frag g g) (u : Word Frag g k) :
    (calibration g (resource g ⟨k, v.append u⟩) : ℝ) ≤
      (calibration g (resource g ⟨g, v⟩) : ℝ) + (calibration g (resource g ⟨k, u⟩) : ℝ) := by
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, _, heps, hbill, _⟩ := hall g
  rw [hbill ⟨k, v.append u⟩, hbill ⟨g, v⟩, hbill ⟨k, u⟩]
  show epsilon g * ((keptByFragments keptFrag g (v.append u)).card : ℝ) ≤
    epsilon g * ((keptByFragments keptFrag g v).card : ℝ) +
      epsilon g * ((keptByFragments keptFrag g u).card : ℝ)
  rw [what_a_joined_word_keeps keptFrag g v u, ← mul_add]
  have hcard := Finset.card_union_le (keptByFragments keptFrag g v) (keptByFragments keptFrag g u)
  have hc : (((keptByFragments keptFrag g v ∪ keptByFragments keptFrag g u).card : ℕ) : ℝ) ≤
      (((keptByFragments keptFrag g v).card + (keptByFragments keptFrag g u).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  rw [Nat.cast_add] at hc
  exact mul_le_mul_of_nonneg_left hc heps.le

end

end APFB06
