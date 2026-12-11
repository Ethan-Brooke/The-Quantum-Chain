/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06_on_words
title: The place with three marks meets the form proposed for all eleven sentences of the reduced B06, on its own words, with every distinction of a context counted as tested and one unit a record
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the headers of Def_APF_B06_DeclaredInput_r2_proposed_on_words and of
 Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06 list. This seat's
 Thm_APFPaper6_a_mark_and_a_making_at_a_place (pass 86): the statements and proofs of
 keeping_no_record_costs_nothing, a_word_that_keeps_no_record_leaves_the_records and
 the_recorded_side_is_still. Def_APFPaper6_MarkAndMaking (the list of its definitions and, in full,
 keptFrag, resource, calibration, cap, InClass). Def_APFB06_PhysicalDomain (onPhysical,
 physicalDomain), in full.
status: PROVED of SUPPLIED data. A consistency statement: the proposed form of all eleven sentences
 has a world. SUPPLIED and not ruled: that every distinction of a context counts as tested; that
 epsilon is one unit in every context. The form is this seat's proposal for a B06 that is itself a
 proposal and is not installed.
consumes_inputs: none as hypotheses.
statement:
 - (a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context) sentence 11, of the
   world's own domain read on physical objects.
 - (the_mark_world_meets_the_proposed_form_of_the_reduced_B06_on_words) the form holds.
 - (a_protocol_that_keeps_a_record_changes_what_is_recorded) something moves in this world: in each
   context a protocol that keeps a record runs from a raw state where a distinction of the domain
   reads false to one where it reads true. So sentence 11 forbids something here.
not claimed: that the proposed form is faithful to the sentences or is a declared form; that the
 reduced B06 is installed; that a world on the grid or with two ways meets the form. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_on_words
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- A word that begins and ends in a context and keeps no record changes how no distinction of that
context's domain reads. -/
theorem a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context (g : Fin 3)
    (W : Word Fr g g) (x y : St)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag g W = ∅) (hex : Executes step W x y)
    (f : APFB01.PhysicalState (InClass g) → Bool)
    (hf : f ∈ APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g)) :
    f (APFB01.physicalClass (InClass g) y) = f (APFB01.physicalClass (InClass g) x) := by
  obtain ⟨d, rfl⟩ := hf
  have h : y.1 = x.1 := a_word_that_keeps_no_record_leaves_the_records g W hk x y hex
  show d.val y = d.val x
  rcases d.property with e | e
  · rw [e]
    show y.1 (g, true) = x.1 (g, true)
    rw [h]
  · rw [e]
    show y.1 (g, false) = x.1 (g, false)
    rw [h]

/-- The place with three marks meets the form proposed for all eleven sentences of the reduced B06. -/
theorem the_mark_world_meets_the_proposed_form_of_the_reduced_B06_on_words :
    APFB06.AmendedB06_20261118_proposed_on_words (Record := fun _ => Rc) step resource calibration
      cap (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      (actualJoint each_distinction_respects) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s)
      (fun _ _ => True) (fun _ => 1) :=
  ⟨the_mark_world_meets_the_proposed_form_of_the_reduced_B06, keeping_no_record_costs_nothing,
    fun g W x y hk hex f hf =>
      a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context g W x y hk hex f hf⟩

/-- Something moves in this world: in each context a protocol that keeps a record runs from a raw
state where a distinction of the context's domain reads false to one where it reads true. -/
theorem a_protocol_that_keeps_a_record_changes_what_is_recorded (g : Fin 3) :
    ∃ p : Pr g, (g, true) ∈ maint g p ∧ ∃ x y : St, Executes step p.val.2 x y ∧
      ∃ f ∈ APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g),
        f (APFB01.physicalClass (InClass g) x) = false ∧
        f (APFB01.physicalClass (InClass g) y) = true := by
  have hp : gain g true ∈ protocols g := by
    intro r hr
    have hr' : r ∈ ({(g, true)} : Finset Rc) ∪ ∅ := hr
    rw [Finset.union_empty, Finset.mem_singleton] at hr'
    rw [hr']
  refine ⟨⟨gain g true, hp⟩, ?_, (fun _ => false, ⟨1, 0, 0, 0⟩),
    made g true (fun _ => false, ⟨1, 0, 0, 0⟩), ?_, ?_⟩
  · show (g, true) ∈ (↑(({(g, true)} : Finset Rc) ∪ ∅) : Set Rc)
    rw [Finset.union_empty]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  · exact ⟨made g true (fun _ => false, ⟨1, 0, 0, 0⟩), ⟨Or.inl one_ne_zero, rfl⟩, rfl⟩
  · refine ⟨APFB06.onPhysical (InClass g) (dd g true).val (each_distinction_respects g (dd g true)),
      ⟨dd g true, rfl⟩, rfl, ?_⟩
    exact (after_a_gain_its_record_reads_true_and_can_be_read g true (fun _ => false, ⟨1, 0, 0, 0⟩)).1

end APFPaper6.MarkWorld
