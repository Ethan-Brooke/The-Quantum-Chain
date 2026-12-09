/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_with_the_outputs_listed_a_knock_can_turn_a_held_difference_under_a_drawn_mark_where_no_side_shows_it_the_next_knock_turns_it_out_and_a_settled_marks_side_is_its_outputs_compared
title: With the outputs on the list, a knock can turn a held difference under a drawn mark, where no side
 shows it, and the next knock turns it out again; and among settled states with nothing drawn the first
 mark's side is its two outputs' sides compared
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 07:58 Pacific: "Tee 'em up", of the three calls
 this seat named at about 00:37 on what a free knock would need. A direction; not a ruling. This file is
 typed for call B (how the ruling of 2026-11-18 14:37 HST reads if a knock keeps no record) and call C
 (states where the ring is not settled). ON FILE AND USED AS LEMMAS: this seat's files of 2026-12-05 00:16
 and 00:35 and its context and knock; the builder's row 353, the input of a settled state is whether its two
 outputs read alike. Statement 1 is that row carried to this seat's context.
status: PROVED, of SUPPLIED data: the builder's world of marks with anything inside, this seat's context in
 it and its knock. Nothing is derived from the six inputs.
statement: in words. "Settled" is said of a state whose first ring one more step leaves as it is, in value.
 1. Among settled states with nothing at the own cells of the first mark and its two outputs, the mark's
    side reads marked exactly when the two outputs' sides differ.
 2. Two settled states with the same records drawn (the first mark's and the first output's), which differ
    in the second output's distinction and in no other, are taken by one knock to two states that agree in
    all six sides, and by a second knock to two states that differ in the second output's distinction again.
note: What it shows. Said of the six sides at one time, "a process that keeps no record takes no two states
 that differ in some distinction to two that agree in every distinction" is not met by a free knock, even
 between states with the same records drawn: the difference is turned under a drawn mark. It is not lost:
 the next knock turns it out, and this seat's file of 00:35 has that a knock from settled states is one to
 one on the values of the cells. So "loses nothing", if that is how the ruling is read, has to be said of
 the state and not of the sides at one time. Statement 1 bears on keeping a context to settled states: there
 the three held sides are tied. WHAT IT DOES NOT SHOW. How the ruling is to be read; that is the author's.
 Whether a context kept to settled states has every assignment of its sides; that is not checked. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_with_the_outputs_listed_a_knock_from_settled_states_draws_nothing_holds_no_side_and_loses_nothing_yet_carries_a_difference_from_one_output_to_the_other

set_option autoImplicit false

namespace APFSib.AHeldDifferenceUnderADrawnMark

open LawsOfForm APFMark.Inside APFSib.OutputsOnTheList APFSib.TheOutputsOnTheList
  APFSib.AKnockWithTheOutputsListed

/-- **1. Among settled states with nothing at the own cells of the first mark and its two outputs, the mark's
side reads marked exactly when the two outputs' sides differ.** -/
theorem among_settled_states_with_nothing_drawn_the_first_marks_side_is_its_two_outputs_sides_compared
    (z : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))))
    (h0 : value (z.1 (0 : Fin 6)) = false) (h2 : value (z.1 (2 : Fin 6)) = false)
    (h3 : value (z.1 (3 : Fin 6)) = false) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6) z =
      !(decide
        (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z)) := by
  obtain ⟨a0, _, a2, a3, _, _⟩ := the_six_sides_of_a_state_cell_by_cell z
  have hin : value (z.2 (0 : Fin 18)) =
      decide (value (z.2 (4 : Fin 18)) = value (z.2 (8 : Fin 18))) :=
    APFPaper5.K1.SettledByTwoOutputs.the_input_of_a_settled_state_is_whether_its_two_outputs_read_alike
      _ _ hz
  rw [a0, a2, a3, h0, h2, h3, hin]
  simp

/-- **2. Two settled states with the same records drawn, which differ in the second output's distinction and
in no other, are taken by one knock to two states that agree in all six sides, and by a second knock to two
that differ in the second output's distinction again.** Both have the first mark's and the first output's
own cells marked. The first has cells 3, 5 and 8 marked off the list; the second has the cell inside the
first mark and cells 3, 6 and 7. -/
theorem a_knock_turns_a_held_difference_under_a_drawn_mark_and_the_next_knock_turns_it_out_again :
    APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath
        ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
          fun j => if j.val = 3 ∨ j.val = 5 ∨ j.val = 8 then marked else Form.blank) :
          APFMark.Listed.St (5, 17))))) ∧
      APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath
        ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
          fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17))))) ∧
      (∀ i : Fin 6,
        (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
              fun j => if j.val = 3 ∨ j.val = 5 ∨ j.val = 8 then marked else Form.blank) :
              APFMark.Listed.St (5, 17)) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
              fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))) ↔ i ≠ 3) ∧
      (∀ i : Fin 6,
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            (knockFirstListed ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
              fun j => if j.val = 3 ∨ j.val = 5 ∨ j.val = 8 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            (knockFirstListed ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
              fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
              APFMark.Listed.St (5, 17)))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6)
          (knockFirstListed (knockFirstListed
            ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
              fun j => if j.val = 3 ∨ j.val = 5 ∨ j.val = 8 then marked else Form.blank) :
              APFMark.Listed.St (5, 17)))) ≠
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6)
          (knockFirstListed (knockFirstListed
            ((fun k => if k.val = 0 ∨ k.val = 2 then marked else Form.blank,
              fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
              APFMark.Listed.St (5, 17)))) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl
  · show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl

end APFSib.AHeldDifferenceUnderADrawnMark
