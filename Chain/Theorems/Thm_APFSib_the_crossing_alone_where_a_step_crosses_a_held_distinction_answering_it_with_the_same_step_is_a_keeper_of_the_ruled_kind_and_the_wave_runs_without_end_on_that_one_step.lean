/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_crossing_alone_where_a_step_crosses_a_held_distinction_answering_it_with_the_same_step_is_a_keeper_of_the_ruled_kind_and_the_wave_runs_without_end_on_that_one_step
title: The crossing alone gives the wave: the keeper can be the same step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 17:01 Pacific: "lets use this exercise to think about
 changes to the inputs - what is the elemental form of the missing ingredient?" A direction and no ruling.
 This seat's file of today on the sentence and a keeper of the ruled kind, imported, and its typed term for a
 step that crosses a distinction (APFSib.Basement.CrossesAt, 26 November). Near it and not read: the
 builder's file on a hold that undoes itself being back in two steps.
status: PROVED as stated. Built at this seat with no message. Nothing is derived from the inputs: that any
 context has a step that crosses a held distinction is the hypothesis. No form of an input is typed or
 proposed here.
statement: in words. Let one step cross a distinction at every state, and let what is held stay held when
 that step is done twice. Take that step as the only perturbation, and let the answer to it be the same
 step again. Then the answer is a keeper of the ruled kind: it puts a held state back up to a change the
 perturbation cannot see, namely the step done twice. So from every held state the side is turned over and
 brought back without end, on that one step. No second ingredient is asked: no protocol given from outside,
 no hinge, no form of a record.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_sentence_and_a_keeper_of_the_ruled_kind_give_the_wave_without_end_with_no_hinge_the_basements_crossing_gives_the_sentence_and_the_sentence_gives_the_hinge_only_with_more

set_option autoImplicit false

namespace APFSib.CrossingAlone

open LawsOfForm APFPaper1.Enforce APFPaper5.K1 APFSib.Enforceable

/-- Answering a crossing with the same crossing is a keeper of the ruled kind. -/
theorem where_a_step_crosses_a_distinction_answering_it_with_the_same_step_is_a_keeper_of_the_ruled_kind
    {X D : Type*} (held : X → Prop) (reads : D → X → Bool) (re : X → X) (d : D)
    (hc : APFSib.Basement.CrossesAt reads re d)
    (hheld : ∀ x, held x → held (re (re x))) :
    PutsBackUpToUnseen ({re} : Set (X → X)) held (reads d)
      (fun (_ : Unit) (t : X → X) (x : X) => re (t x)) () := by
  intro t ht x _
  rw [Set.mem_singleton_iff] at ht
  refine ⟨fun y => re (re y), ⟨fun y => ?_, hheld, fun s hs y => ?_⟩, by rw [ht]⟩
  · rw [hc (re y), hc y]; exact Bool.not_not _
  · rw [Set.mem_singleton_iff] at hs
    rw [hs]

/-- So from every held state the side is turned over and brought back without end, on that one step. -/
theorem where_a_step_crosses_a_held_distinction_the_wave_runs_without_end_on_that_step_alone
    {X D : Type*} (held : X → Prop) (reads : D → X → Bool) (re : X → X) (d : D)
    (hc : APFSib.Basement.CrossesAt reads re d)
    (hheld : ∀ x, held x → held (re (re x))) (x : X) (hx : held x) :
    ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = re (re (e j)) ∧
        reads d (e j) = oscillator (reads d x) (2 * j) ∧
        reads d (re (e j)) = oscillator (reads d x) (2 * j + 1) := by
  obtain ⟨e, h0, h⟩ :=
    APFSib.SentenceToRuledWave.where_a_distinctions_re_entry_crosses_it_and_is_one_of_the_steps_a_keeper_of_the_ruled_kind_gives_the_wave_without_end_on_the_re_entry
      ({re} : Set (X → X)) held reads re d hc (Set.mem_singleton re)
      (fun (_ : Unit) (t : X → X) (y : X) => re (t y)) ()
      (where_a_step_crosses_a_distinction_answering_it_with_the_same_step_is_a_keeper_of_the_ruled_kind
        held reads re d hc hheld) x hx
  exact ⟨e, h0, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩

end APFSib.CrossingAlone
