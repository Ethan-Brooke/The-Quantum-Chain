/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_from_the_basements_reading_of_held_the_rulings_on_enforceable_and_on_the_keeper_follow_with_the_re_entry_as_the_step_and_as_the_answer_and_the_reading_runs_as_the_wave
title: Two rulings at the top of the tree, from the basement's reading of a held state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-03 17:15 Pacific: "lets look more closely at it all and
 see if there is a way to derive the rulings at the top of the tree from his work". A direction and no ruling.
 The archive's Laws of Form, series VI, theorem oscillation (statement read today on the author's computer;
 its proof was not read). This seat's typed terms of 26 November for the ruling of that date (ReEnters, HeldOn,
 HeldIsAMarkThatReEnters). The builder's definition of 26 November of putting back as far as runs of
 perturbations can tell. Said before in this seat's drafts of 26 November, which are not in this tree: that a
 held state runs as its distinction turned over.
status: PROVED as stated. Built at this seat with no message. The ruled reading of 26 November is a named
 hypothesis of every theorem. Nothing is derived from the inputs. That any context of the inputs has a held
 state is not shown.
statement: in words. Take the ruled reading: the reading of a held state along its own re-entry is a mark that
 re-enters. Then: 1. Along the re-entry the reading is turned over at every step, comes back every second
 step, and runs as the wave of the mark. 2. What is held stays held along its re-entry. 3. The ruling on
 enforceable: where the re-entry is one of the steps, at each held state some step would turn the
 distinction. 4. The ruling on the keeper, in the builder's form of 26 November: with the re-entry as the
 perturbation and the same re-entry as the answer, a held state is put back as far as runs of perturbations
 can tell. So a keeper exists. Not derived here: the ruled reading itself, and that the perturbation and the
 answer are the re-entry.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHeldStateIsAMarkThatReEnters
import Definitions.Def_APFSib_AtEachHeldStateSomeStepWouldTurnTheDistinction
import Definitions.Def_APFPaper5_K1_PutBackAsFarAsRunsOfPerturbationsCanTell
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.FromTheBasement

open LawsOfForm APFSib.Basement APFPaper1.Enforce APFSib.Enforceable

/-- The value of a mark crossed is the other value. -/
theorem the_value_of_a_mark_crossed_is_the_other_value (b : Bool) :
    value (Form.cross (normal b)) = !b := by
  cases b <;> rfl

/-- 1. Along the re-entry of a held state the reading is turned over at every step. -/
theorem under_the_ruled_reading_the_re_entry_turns_the_reading_of_a_held_state_over_at_every_step
    {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : D) (h : HeldIsAMarkThatReEnters reads allows K reenter d)
    (x : X) (hx : HeldOn allows K reenter x) (t : Nat) :
    reads d (reenter^[t + 1] x) = !reads d (reenter^[t] x) := by
  have h1 := h x hx t
  simp only [the_value_of_a_mark_crossed_is_the_other_value] at h1
  exact h1

/-- 1. It comes back every second step. -/
theorem under_the_ruled_reading_the_reading_of_a_held_state_comes_back_every_second_step
    {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : D) (h : HeldIsAMarkThatReEnters reads allows K reenter d)
    (x : X) (hx : HeldOn allows K reenter x) (t : Nat) :
    reads d (reenter^[t + 2] x) = reads d (reenter^[t] x) := by
  rw [show t + 2 = t + 1 + 1 from rfl,
    under_the_ruled_reading_the_re_entry_turns_the_reading_of_a_held_state_over_at_every_step reads allows K
      reenter d h x hx (t + 1),
    under_the_ruled_reading_the_re_entry_turns_the_reading_of_a_held_state_over_at_every_step reads allows K
      reenter d h x hx t]
  exact Bool.not_not _

/-- 1. It runs as the wave of the mark. -/
theorem under_the_ruled_reading_the_reading_of_a_held_state_along_its_re_entry_is_the_wave_of_the_mark
    {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : D) (h : HeldIsAMarkThatReEnters reads allows K reenter d)
    (x : X) (hx : HeldOn allows K reenter x) (t : Nat) :
    reads d (reenter^[t] x) = oscillator (reads d x) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [under_the_ruled_reading_the_re_entry_turns_the_reading_of_a_held_state_over_at_every_step reads allows
      K reenter d h x hx k, ih]
    rfl

/-- 2. What is held stays held along its re-entry. -/
theorem what_is_held_stays_held_along_its_re_entry
    {X Rec : Type*} (allows : Rec → X → Prop) (K : Finset Rec) (reenter : X → X)
    (x : X) (hx : HeldOn allows K reenter x) (n : Nat) :
    HeldOn allows K reenter (reenter^[n] x) := by
  intro t
  rw [← Function.iterate_add_apply]
  exact hx (t + n)

/-- 3. The ruling on enforceable: at each held state the re-entry would turn the distinction. -/
theorem under_the_ruled_reading_at_each_held_state_some_step_would_turn_the_distinction_where_the_re_entry_is_a_step
    {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : D) (h : HeldIsAMarkThatReEnters reads allows K reenter d)
    (steps : Set (X → X)) (hre : reenter ∈ steps) :
    AtEachHeldStateSomeStepWouldTurn steps (HeldOn allows K reenter) (reads d) := by
  intro x hx
  refine ⟨reenter, hre, ?_⟩
  have h1 : reads d (reenter x) = !reads d x :=
    under_the_ruled_reading_the_re_entry_turns_the_reading_of_a_held_state_over_at_every_step reads allows K
      reenter d h x hx 0
  rw [h1]
  cases reads d x <;> decide

/-- A run of perturbations that are all one step is that step done as many times. -/
theorem a_run_of_one_step_is_that_step_done_as_many_times {X : Type*} (re : X → X) :
    ∀ (ts : List (X → X)), (∀ t ∈ ts, t ∈ ({re} : Set (X → X))) → ∀ y : X,
      List.foldr (fun t z => t z) y ts = re^[ts.length] y
  | [], _, _ => rfl
  | a :: l, hts, y => by
    have ha : a = re := by simpa using hts a (by simp)
    have hl : ∀ t ∈ l, t ∈ ({re} : Set (X → X)) := fun t ht => hts t (List.mem_cons_of_mem _ ht)
    rw [List.foldr_cons, a_run_of_one_step_is_that_step_done_as_many_times re l hl y, ha, List.length_cons,
      Function.iterate_succ_apply']

/-- 4. The ruling on the keeper: answering the re-entry with the re-entry puts a held state back as far as
runs of perturbations can tell. -/
theorem under_the_ruled_reading_answering_the_re_entry_with_the_re_entry_puts_a_held_state_back_as_far_as_runs_can_tell
    {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : D) (h : HeldIsAMarkThatReEnters reads allows K reenter d) :
    PutsBackAsFarAsRunsCanTell ({reenter} : Set (X → X)) (HeldOn allows K reenter) (reads d)
      (fun (_ : Unit) (t : X → X) (x : X) => reenter (t x)) () := by
  intro t ht x hx
  have ht' : t = reenter := by simpa using ht
  rw [ht']
  refine ⟨what_is_held_stays_held_along_its_re_entry allows K reenter x hx 2, ?_⟩
  intro ts hts
  rw [a_run_of_one_step_is_that_step_done_as_many_times reenter ts hts,
    a_run_of_one_step_is_that_step_done_as_many_times reenter ts hts]
  have e : reenter^[ts.length] (reenter (reenter x)) = reenter^[ts.length + 2] x :=
    (Function.iterate_add_apply reenter ts.length 2 x).symm
  rw [e]
  exact
    under_the_ruled_reading_the_reading_of_a_held_state_comes_back_every_second_step reads allows K reenter d
      h x hx ts.length

end APFSib.FromTheBasement
