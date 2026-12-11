/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 339, 2026-12-02; not gated, not reviewed)
name: APFOne_in_the_one_world_no_step_undraws_a_grid_record_so_no_grid_record_is_a_mark_that_re_enters_along_a_step_its_words_carry_out
title: In the one world no step undraws a grid record, so no grid record is a mark that re-enters along a step its
 words carry out
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's MSG_394 (2026-12-02 11:10 Pacific), section 3, and MSG_395, section 4, item 2: "is
 there a step of the grid half at gTwo that crosses a grid distinction the occupant leaves unrecorded?". Her links
 page, version 5, section 7, item 2: the builder's three scratch theorems "as a row if it is wanted. His to say."
 This seat's reading of 12:26, which typed them in scratch. The one world (APFOne: Fr, step, act); the tied grid's
 fragments (APFPaper6.TiedGrid: act, made, madePair). Sib's row 283 (APFSib.BasementHingeThm), its theorem
 a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters, and the basement's ReEnters.
status: PROVED, from the files named. Nothing is ruled or assumed.
statement: in words.
 1. (grid_records_stay_drawn) Every fragment of the one world leaves a drawn grid record drawn. A grid making sets a
    record; the grid's reads and ticks, the marks' fragments and the coupled step leave the grid's records as they
    were.
 2. (grid_records_stay_drawn_along_words) So does every word.
 3. (in_the_one_world_along_a_step_its_words_carry_out_no_grid_record_is_a_mark_that_re_enters) Let a step of a
    context take each state to a state that some word of the context runs to from it. Then along that step, at no
    state does a grid record read as a mark that re-enters.
note: What it shows. If the grid's held distinctions are its record readings, no step the one world's words carry
 out crosses one, at the occupant of record (gTwo) or in any context. So the world of record does not meet the
 basement's last sentence on the grid's records. What it does not show. Anything of readings that are not records.
 The sign of the grid's field is turned by two coupled knocks (Seeker's PhaseWire, built beside the tree), and
 nothing here speaks of it. Nothing here says whether the grid's held distinctions are its records. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Theorems.Thm_APFSib_where_a_distinctions_re_entry_crosses_it_and_is_a_perturbation_whatever_maintains_it_draws_it_and_the_still_world_and_the_mark_worlds_records_and_sides_have_no_mark_that_re_enters

set_option autoImplicit false

namespace APFOne.GridRecordsThm

open APFOne APFPaper1.Continuation

/-- **Every fragment of the one world leaves a drawn grid record drawn.** -/
theorem grid_records_stay_drawn {g h : Ctx} (f : Fr g h) (x : St g) (y : St h)
    (hs : step g h f x y) (r : APFPaper6.TiedGrid.Rc) (hr : x.1.1 r = true) : y.1.1 r = true := by
  obtain ⟨_, rfl⟩ := hs
  cases f with
  | grid b f =>
    cases f <;> simp_all [act, APFPaper6.TiedGrid.act, APFPaper6.TiedGrid.made,
      APFPaper6.TiedGrid.madePair, Function.update_apply]
  | marks a f => simpa [act] using hr
  | knockBoth a => simpa [act] using hr

/-- **So does every word.** -/
theorem grid_records_stay_drawn_along_words {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (hw : Executes step w x y) (r : APFPaper6.TiedGrid.Rc) (hr : x.1.1 r = true) : y.1.1 r = true := by
  induction w with
  | nil _ => cases hw; exact hr
  | cons f w ih =>
    obtain ⟨z, hz, hzw⟩ := hw
    exact ih _ _ hzw (grid_records_stay_drawn f _ z hz r hr)

/-- **Along a step the world's words carry out, no grid record is a mark that re-enters.** -/
theorem in_the_one_world_along_a_step_its_words_carry_out_no_grid_record_is_a_mark_that_re_enters
    {g : Ctx} (re : St g → St g) (hw : ∀ x : St g, ∃ w : Word Fr g g, Executes step w x (re x))
    (r : APFPaper6.TiedGrid.Rc) (x : St g) : ¬ APFSib.Basement.ReEnters (fun t => (re^[t] x).1.1 r) :=
  APFSib.BasementHingeThm.a_reading_that_no_step_takes_from_drawn_to_undrawn_is_nowhere_a_mark_that_re_enters
    (fun y : St g => y.1.1 r) re (fun y hy => by
      obtain ⟨w, hw'⟩ := hw y
      exact grid_records_stay_drawn_along_words w y (re y) hw' r hy) x

end APFOne.GridRecordsThm
