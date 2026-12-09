/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFMark_where_the_first_mark_is_not_drawn_a_knock_merges_no_two_held_states_with_the_same_records_and_a_places_two_outputs_take_every_pair_of_sides_on_held_states
title: Where the first mark is not drawn, a knock merges no two held states with the same records; and a place's
 two outputs take every pair of sides on held states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 08:25 Pacific: "Yes on 18 and 19, Proceed as
 advised" (record 115), to this seat's next step: the two machine searches of pass 386, typed as theorems over
 K1's `held`. Rulings named, by the records on file: call 18 (record 115), the ruling of 18 November read of
 the distinctions together; call 19 (record 115), "held" there is held states, marks that re-enter, which are
 settled rings (26 November 20:39); call 20 (record 114), where a mark is drawn a knock that turns a held
 difference under it is charged; call 1 (record 109), a place's own distinctions are its two outputs; B02, every
 combination of sides held. Imported: Sib's row 400, and through it her rows 395 and 398 and this seat's row 353.
status: PROVED, of the context of two modulators with the four outputs on the list (Sib's typing, rows 394 and
 395, SUPPLIED). Statement 1 has no hypothesis but its data. Statement 2 is about four states written out. Nothing
 is derived from the six inputs alone.
statement: in words. Held states are those whose first ring is settled, K1's `held`.
 1. Where the first mark's own cell is not drawn, a knock takes no two held states with the same records that
    differ in some distinction to two that agree in every distinction. That is the ruling of 18 November, read of
    the distinctions together (call 18), met by the knock in the scope where it keeps no record. Where the mark is
    drawn the knock is charged (call 20), and Sib's row 400, statement 2 shows a merge there.
 2. On held states with nothing drawn, the first modulator's two outputs take every pair of sides. So keeping to
    held states (call 19) loses none of a place's own combinations (call 1, B02). The mark's side beside them is
    their comparison (Sib's row 400, statement 1), not a further distinction.
note: These are the two machine searches of pass 386, now theorems. Statement 1 rests on the settled ring's input
 being whether its two outputs read alike (row 353): it is what lets the outputs' difference be read back when one
 of them is drawn. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_with_the_outputs_listed_a_knock_can_turn_a_held_difference_under_a_drawn_mark_where_no_side_shows_it_the_next_knock_turns_it_out_and_a_settled_marks_side_is_its_outputs_compared

set_option autoImplicit false

namespace APFMark.TheKnockOnHeldStates

open LawsOfForm APFMark.Inside APFSib.OutputsOnTheList APFSib.TheOutputsOnTheList
  APFSib.AKnockWithTheOutputsListed

/-- **1. Where the first mark is not drawn, a knock merges no two held states with the same records.** -/
theorem where_the_first_mark_is_not_drawn_a_knock_takes_no_two_held_states_with_the_same_records_that_differ_in_a_distinction_to_two_that_agree_in_every_one
    (z z' : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))))
    (hz' : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z'))))
    (hrec : ∀ k : Fin 6, value (z.1 k) = value (z'.1 k)) (h0 : value (z.1 (0 : Fin 6)) = false)
    (h : ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i (knockFirstListed z')) :
    ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z' := by
  have second : ∀ (y : APFMark.Listed.St (5, 17)) (m : Fin 9),
      value ((knockFirstListed y).2 ⟨m.val + 9, by omega⟩) = value (y.2 ⟨m.val + 9, by omega⟩) := by
    intro y m
    have h1 := (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell y).1
    have h2 := (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
      (underneath y)).2
    rw [← h1] at h2
    have h3 := congrArg (fun s : St modulator => value (s.2 m)) h2
    simpa [secondOf, underneath] using h3
  have own : ∀ y : APFMark.Listed.St (5, 17), (knockFirstListed y).1 = y.1 := fun y =>
    (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell y).2
  have in0 := APFPaper5.K1.SettledByTwoOutputs.the_input_of_a_settled_state_is_whether_its_two_outputs_read_alike
    _ _ hz
  have in0' := APFPaper5.K1.SettledByTwoOutputs.the_input_of_a_settled_state_is_whether_its_two_outputs_read_alike
    _ _ hz'
  obtain ⟨_, k4, k8⟩ := from_a_settled_state_a_knock_leaves_the_ring_settled_and_turns_the_two_output_cells_a_quarter
    z hz
  obtain ⟨_, k4', k8'⟩ :=
    from_a_settled_state_a_knock_leaves_the_ring_settled_and_turns_the_two_output_cells_a_quarter z' hz'
  have c0 := a_knock_turns_the_cell_inside_the_first_mark_over z
  have c0' := a_knock_turns_the_cell_inside_the_first_mark_over z'
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := the_six_sides_of_a_state_cell_by_cell z
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := the_six_sides_of_a_state_cell_by_cell z'
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := the_six_sides_of_a_state_cell_by_cell (knockFirstListed z)
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := the_six_sides_of_a_state_cell_by_cell (knockFirstListed z')
  rw [own z] at u0 u1 u2 u3 u4 u5
  rw [own z'] at v0 v1 v2 v3 v4 v5
  have e9 : value ((knockFirstListed z).2 9) = value (z.2 9) := second z 0
  have e13 : value ((knockFirstListed z).2 13) = value (z.2 13) := second z 4
  have e17 : value ((knockFirstListed z).2 17) = value (z.2 17) := second z 8
  have e9' : value ((knockFirstListed z').2 9) = value (z'.2 9) := second z' 0
  have e13' : value ((knockFirstListed z').2 13) = value (z'.2 13) := second z' 4
  have e17' : value ((knockFirstListed z').2 17) = value (z'.2 17) := second z' 8
  have g0 := h 0
  have g1 := h 1
  have g2 := h 2
  have g3 := h 3
  have g4 := h 4
  have g5 := h 5
  rw [u0, v0, c0, c0'] at g0
  rw [u1, v1] at g1
  rw [u2, v2, k4, k4'] at g2
  rw [u3, v3, k8, k8'] at g3
  rw [u4, v4] at g4
  rw [u5, v5] at g5
  have key : ∀ (o2 o3 a0 a4 a8 b0 b4 b8 : Bool),
      a0 = decide (a4 = a8) → b0 = decide (b4 = b8) → (false || !!a0) = (false || !!b0) →
      (o2 || !a8) = (o2 || !b8) → (o3 || a4) = (o3 || b4) →
      (false || !a0) = (false || !b0) ∧ (o2 || a4) = (o2 || b4) ∧ (o3 || a8) = (o3 || b8) := by
    decide
  rw [← hrec 0, h0] at g0
  rw [← hrec 2] at g2
  rw [← hrec 3] at g3
  have hk := key (value (z.1 2)) (value (z.1 3)) (value (z.2 0)) (value (z.2 4)) (value (z.2 8))
    (value (z'.2 0)) (value (z'.2 4)) (value (z'.2 8)) in0 in0' g0 g2 g3
  intro i
  fin_cases i
  · show sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6) z = sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6) z'
    rw [s0, t0, h0, ← hrec 0, h0]
    exact hk.1
  · show sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6) z = sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6) z'
    rw [s1, t1, ← hrec 1]
    rw [e9, e9', ← hrec 1] at g1
    exact g1
  · show sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z = sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z'
    rw [s2, t2, ← hrec 2]
    exact hk.2.1
  · show sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z = sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z'
    rw [s3, t3, ← hrec 3]
    exact hk.2.2
  · show sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z = sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z'
    rw [s4, t4, ← hrec 4]
    rw [e13, e13', ← hrec 4] at g4
    exact g4
  · show sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z = sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z'
    rw [s5, t5, ← hrec 5]
    rw [e17, e17', ← hrec 5] at g5
    exact g5

/-- **2. On held states with nothing drawn, the first modulator's two outputs take every pair of sides.** -/
theorem on_held_states_with_nothing_drawn_the_first_modulators_two_outputs_take_every_pair_of_sides
    (a b : Bool) :
    ∃ z : APFMark.Listed.St (5, 17), APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))) ∧
      (∀ k : Fin 6, z.1 k = Form.blank) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z = a ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z = b := by
  cases a <;> cases b
  · refine ⟨((fun _ => Form.blank, fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked
        else Form.blank) : APFMark.Listed.St (5, 17)), ?_, fun _ => rfl, by decide, by decide⟩
    show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl
  · refine ⟨((fun _ => Form.blank, fun j => if j.val = 3 ∨ j.val = 5 ∨ j.val = 8 then marked else Form.blank) :
        APFMark.Listed.St (5, 17)), ?_, fun _ => rfl, by decide, by decide⟩
    show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl
  · refine ⟨((fun _ => Form.blank, fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 7 then marked else Form.blank) :
        APFMark.Listed.St (5, 17)), ?_, fun _ => rfl, by decide, by decide⟩
    show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl
  · refine ⟨((fun _ => Form.blank, fun j => if j.val = 0 ∨ j.val = 2 ∨ j.val = 4 ∨ j.val = 8 then marked
        else Form.blank) : APFMark.Listed.St (5, 17)), ?_, fun _ => rfl, by decide, by decide⟩
    show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl

end APFMark.TheKnockOnHeldStates
