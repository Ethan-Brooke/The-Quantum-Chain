/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_where_no_perturbation_of_the_class_turns_a_held_side_over_the_hinge_on_all_that_is_held_fails_so_under_the_hinge_a_recorded_side_is_turned_over_at_a_held_state
title: Where no perturbation of the class turns a held side over, the hinge said of all that is held fails; so
 under the hinge a recorded side is turned over at a held state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-02 08:42 Pacific: "proceed", to this seat's line "Next I read the wave theorems
 against row 14". The builder's theorem files of 2026-11-25 on the wave without end (passes 184 to 190), read
 today by their headers and the statement of the last; his definition of the hinge said of all that is held
 (APFPaper1.Enforce.HoldingOnAllThatIsHeldIsDrawing) and his lemma that a protocol that draws no tested
 distinction keeps no record. The hypotheses below are his, word for word, less the keeper.
status: PROVED, from the files named. Both theorems are the first step of his theorem, set out alone.
consumes_inputs: none. No declared form is used. The hinge is NOT RULED and is in no declared form. The forms
 named for sentences of B06 (one record each; every record is drawn) are candidates on file, not declared forms.
statement: in words.
 1. (where_no_perturbation_of_the_class_turns_a_held_side_over_the_hinge_on_all_that_is_held_fails) Take one
    distinction whose record is not empty, where to draw a distinction is to keep its record, every record kept
    is drawn, some protocol draws no tested distinction, and that protocol leaves the distinction reading as a
    perturbation left it. If no perturbation of the class turns that distinction over at any held state, the
    hinge said of all that is held fails.
 2. (under_the_hinge_some_perturbation_of_the_class_turns_a_recorded_side_over_at_a_held_state) So under the
    hinge, with the same, some perturbation of the class turns that distinction over at some held state. No
    keeper is asked.
note: This is what parts a world where nothing moves from the wave without end, among the sentences on file. It
 does not derive motion from the six inputs: the hinge is a hypothesis. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing
import Theorems.Thm_APFPaper5_K1_the_wave_without_end_from_the_forms_on_file_for_B06_and_one_hinge_and_what_holding_at_each_held_state_comes_to

set_option autoImplicit false

namespace APFSib.StillHingeThm

open APFPaper1.Enforce

/-- **Where no perturbation of the class turns a held side over, the hinge on all that is held fails.** -/
theorem where_no_perturbation_of_the_class_turns_a_held_side_over_the_hinge_on_all_that_is_held_fails
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop) (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (d0 : D) (hne : (recordOf d0).Nonempty)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d0 (after n t x) = reads d0 (t x))
    (hstill : ∀ t ∈ pert, ∀ x, held x → reads d0 (t x) = reads d0 x) :
    ¬ HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient usesToRealize := by
  intro hh
  have hm : MaintainsAgainst pert held (reads d0) (after n) := by
    intro t ht x hx
    rw [hfree t x, hstill t ht x hx]
  have hd := hh n d0 hm
  obtain ⟨r, hr⟩ := hne
  exact APFPaper5.K1.a_protocol_that_draws_no_tested_distinction_keeps_no_record maintained sufficient
    usesToRealize tested hevery n hnone ⟨r, (hone n d0).mp hd hr⟩

/-- **Under the hinge some perturbation of the class turns a recorded side over at a held state.** -/
theorem under_the_hinge_some_perturbation_of_the_class_turns_a_recorded_side_over_at_a_held_state
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop)
    (hhinge : HoldingOnAllThatIsHeldIsDrawing pert held reads after maintained sufficient usesToRealize)
    (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (d0 : D) (hne : (recordOf d0).Nonempty)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d0 (after n t x) = reads d0 (t x)) :
    ∃ t ∈ pert, ∃ x, held x ∧ reads d0 (t x) = !reads d0 x := by
  by_contra hno
  have hb : ∀ a b : Bool, a ≠ !b → a = b := by decide
  refine where_no_perturbation_of_the_class_turns_a_held_side_over_the_hinge_on_all_that_is_held_fails
    pert held reads after maintained sufficient usesToRealize tested recordOf hone d0 hne hevery n hnone
    hfree (fun t ht x hx => hb _ _ (fun e => hno ⟨t, ht, x, hx, e⟩)) hhinge

end APFSib.StillHingeThm
