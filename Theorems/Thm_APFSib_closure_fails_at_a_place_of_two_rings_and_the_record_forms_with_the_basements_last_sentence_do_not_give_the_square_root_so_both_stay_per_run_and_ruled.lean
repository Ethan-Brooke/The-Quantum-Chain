/-
APF Foundation Ledger — theorem node (Sib, counting pass 12, 2026-12-11; not gated, not reviewed)
name: APFSib_closure_fails_at_a_place_of_two_rings_and_the_record_forms_with_the_basements_last_sentence_do_not_give_the_square_root_so_both_stay_per_run_and_ruled
title: Closure fails at a place of two rings, and the record forms with the basement's last sentence do not give the square root, so both stay: per run, and ruled
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 09:30 ("derive both opportunities"), on MSG 348 §5: closure by theorem, and the
 square root by theorem. Built on counting pass 10, the master's knock (record 122) and the builder's control
 context for the proposed forms of revision 2026-11-28.1 (PROPOSED, not declared forms; fidelity not certified).
status: PROVED (standard axioms). Both candidates are refuted as stated.
statement: (1) The common knock on two rings is a square root of a crossing of all four outputs that is its own
 undoing and fixes nothing, and its run from one value misses another: closure fails at a place of two rings.
 (2) The control context meets every proposed form with the basement's last sentence; its crossing of both members
 is a run of knocks (two); and no step of it that keeps no record is a square root of a crossing that is its own
 undoing and fixes nothing.
note: What it does. Closure: it is not a theorem of the place, and need not be an input; it is the one-ring case.
 Counting pass 10 item 1 needs no closure: every run of such a step is a run of knocks on two outputs. A place of n
 rings has many runs, one product of rings (call 26). So the chain should cite pass 10 item 1, per run, and drop
 closure. Correction to MSG 348 and the TEE_UP of calls 38 to 43: B06's "and nothing else" is said of the price
 (epsilon for each record kept, and nothing else), not of what is held; it is no source of closure. The square
 root: the typed record sentences, a hold keeping no record, and the basement's last sentence are met by a world
 whose record-free crossing comes back in two; and the master already shows that on a joint pair a step keeping the
 tie is its own reverse and never the quarter turn (imported by the control). So the quarter turn is not a
 record-free step on a recorded pair; it lives where the pair is unrecorded, and call 43's square root stays ruled.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_step_that_is_a_square_root_of_a_crossing_fixing_nothing_runs_as_knocks_on_two_outputs_and_with_closure_the_held_values_are_the_four_pairs
import Theorems.Thm_APFB06_a_control_context_meets_the_proposed_forms_of_revision_2026_11_28_1_and_the_basements_last_sentence_with_its_crossing_carrying_the_knock_no_gate_and_carrying_three_four_a_gate

set_option autoImplicit false

namespace APFSib.SquareRoot

open APFPaper5.K2.RunOfKnocks

/-- **1. Closure is not had at a place of two rings.** The common knock on two rings is a square root of a crossing
(of all four outputs) that is its own undoing and fixes nothing; yet its run from one value misses another value. -/
theorem the_common_knock_on_two_rings_is_a_square_root_of_a_crossing_fixing_nothing_and_has_more_than_one_run :
    (∀ p : (Bool × Bool) × (Bool × Bool), (knock (knock p.1), knock (knock p.2)) =
        ((!p.1.1, !p.1.2), (!p.2.1, !p.2.2))) ∧
    (∀ p : (Bool × Bool) × (Bool × Bool), ((!p.1.1, !p.1.2), (!p.2.1, !p.2.2)) ≠ p) ∧
    ∀ n : ℕ, (fun p : (Bool × Bool) × (Bool × Bool) => (knock p.1, knock p.2))^[n] ((false, false), (false, false)) ≠
      ((false, false), (false, true)) := by
  refine ⟨by decide, by decide, ?_⟩
  have key : ∀ n : ℕ, (fun p : (Bool × Bool) × (Bool × Bool) => (knock p.1, knock p.2))^[n]
      ((false, false), (false, false)) ∈
      ({((false, false), (false, false)), ((true, false), (true, false)), ((true, true), (true, true)),
        ((false, true), (false, true))} : Finset ((Bool × Bool) × (Bool × Bool))) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      revert ih
      generalize (fun p : (Bool × Bool) × (Bool × Bool) => (knock p.1, knock p.2))^[n]
        ((false, false), (false, false)) = q
      revert q; decide
  intro n h
  have := key n
  rw [h] at this
  revert this; decide

/-- **2. The record forms and the basement's last sentence do not give the square root.** In the builder's control
context, which meets every proposed form of revision 2026-11-28.1 with the basement's last sentence, the steps
that keep no record are doing nothing and the crossing of both members; the crossing is a run of knocks (two of
them); and no step that keeps no record is a square root of a crossing that is its own undoing and fixes nothing. -/
theorem the_record_forms_and_the_basements_last_sentence_do_not_give_the_square_root :
    APFB06.FormsAtRevision1128.MeetsTheProposedForms APFB06.FormsAtRevision1128.Control.reads
        APFB06.FormsAtRevision1128.Control.allows APFB06.FormsAtRevision1128.Control.recOf
        APFB06.FormsAtRevision1128.Control.of APFB06.FormsAtRevision1128.Control.K
        APFB06.FormsAtRevision1128.Control.S APFB06.FormsAtRevision1128.Control.run
        APFB06.FormsAtRevision1128.Control.keeps 1 ∧
    IsRunOfKnocks (APFB06.FormsAtRevision1128.Control.run 1) ∧
    ∀ g : Fin 5, APFB06.FormsAtRevision1128.Control.keeps g = ∅ →
      ¬ ∃ C : Bool × Bool → Bool × Bool, (∀ h, C (C h) = h) ∧ (∀ h, C h ≠ h) ∧
        ∀ h, APFB06.FormsAtRevision1128.Control.run g (APFB06.FormsAtRevision1128.Control.run g h) = C h := by
  refine ⟨APFB06.FormsAtRevision1128.Control.the_control_context_meets_every_proposed_form, ⟨2, ?_⟩, ?_⟩
  · funext x
    rcases x with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · intro g hg ⟨C, _, hCfree, hS⟩
    have hg' := (APFB06.FormsAtRevision1128.Control.the_steps_that_keep_no_record_are_doing_nothing_and_the_crossing.1 g).1 hg
    apply hCfree (false, false)
    rw [← hS]
    rcases hg' with rfl | rfl <;> rfl

end APFSib.SquareRoot
