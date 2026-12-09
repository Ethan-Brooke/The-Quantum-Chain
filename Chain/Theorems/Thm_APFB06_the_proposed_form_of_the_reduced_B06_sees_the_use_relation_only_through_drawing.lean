/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFB06_the_proposed_form_of_the_reduced_B06_sees_the_use_relation_only_through_drawing
title: The proposed form of the reduced B06 with the bill said of processes sees the use relation only through drawing: with the same joint class, two use relations that let each protocol draw the same tasks give the same form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 21:09 Pacific time: "Let’s close the bigger gaps". A direction. No
 ruling. Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes; the theorems on drawing of this pass.
status: Ordinary logic on the proposed form, whose fidelity is NOT CERTIFIED. No declared input is used.
statement: in words.
 1. If two use relations let each protocol of each context draw the same tasks, from what its fragments
    keep, then with one joint class the proposed form holds under one exactly when it holds under the other.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFPaper1_the_ledgers_vocabulary_sees_the_use_relation_only_through_drawing_so_two_use_relations_that_draw_alike_give_the_same_costs_classes_and_clauses

set_option autoImplicit false

namespace APFB06

open APFPaper1.Continuation APFPaper1.Source

/-- 1. With one joint class, two use relations that draw alike give the same proposed form. -/
theorem the_proposed_form_is_the_same_where_use_draws_alike
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint :
      Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (u u' : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
    (epsilon : Context → ℝ)
    (h : ∀ (g : Context) (p : {p // p ∈ protocols g}) (t : Task (Cont step resource calibration C g) (D g)),
      (∃ sigma : Set (Record g),
          sigma ⊆ (fun q : {p // p ∈ protocols g} =>
            (↑(keptByFragments keptFrag g q.val.2) : Set (Record g))) p ∧
          sufficient g p sigma t ∧ u g p t sigma) ↔
        ∃ sigma : Set (Record g),
          sigma ⊆ (fun q : {p // p ∈ protocols g} =>
            (↑(keptByFragments keptFrag g q.val.2) : Set (Record g))) p ∧
          sufficient g p sigma t ∧ u' g p t sigma) :
    AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J actualJoint keptFrag
        sufficient u tested epsilon ↔
      AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J actualJoint keptFrag
        sufficient u' tested epsilon := by
  unfold AmendedB06_proposed_bill_on_processes
  simp only [fun g => drawsExactly_is_the_same_where_use_draws_alike
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (u g) (u' g) (h g),
    fun g => everyPartDrawnAlone_is_the_same_where_use_draws_alike
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (u g) (u' g) (h g),
    fun g => oneRecordEach_is_the_same_where_use_draws_alike
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (u g) (u' g) (h g),
    fun g => everyRecordIsDrawn_is_the_same_where_use_draws_alike
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (u g) (u' g) (h g)]

end APFB06
