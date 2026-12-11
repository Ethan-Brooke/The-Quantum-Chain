/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_with_the_outputs_listed_a_knock_from_settled_states_draws_nothing_holds_no_side_and_loses_nothing_yet_carries_a_difference_from_one_output_to_the_other
title: With the two modulators' four outputs on the list, a knock of the first modulator draws nothing and
 holds no side; from settled states it loses nothing; yet it carries a difference from one output to the
 other, and it brings an output that is drawn and one that is only held to agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 00:24 Pacific: "Proceed as advised", to this seat's
 next step of about 00:19: to check a whole knock from settled states with the outputs listed. A direction;
 not a ruling. ON FILE AND USED AS LEMMAS, not retyped. The builder: a knock given the cell reads as the
 archive's knock, and with the ring settled one knock leaves it settled and is a quarter turn of the two
 outputs (2026-11-26, the modulator as wires of one context); a knock of the first place is a knock of its
 part and leaves the other part (2026-11-26, two modulators in one context); a settled state is one of four
 (2026-12-04, row 353). This seat: its context of 2026-12-04 and row 395. ON FILE AND SET BESIDE THIS. The
 ruling of 2026-11-18 14:37 HST, a process that keeps no record erases nothing held; the author's R4 of
 2026-11-28 11:26 Pacific, "held" there is the distinctions; its typed form of record, the builder's row 100:
 a closed word that keeps no record takes no two states that differ in a distinction to two that agree in
 it. Pass 127's form, set aside by R4 as stronger than the ruling: no such word takes two states with
 different profiles to states with one. Way (a) of 2026-11-28, held by the author (R3; call 56; the inputs
 file's held list). This seat's file of earlier tonight on one step of the ring.
status: PROVED, of SUPPLIED data: the builder's world of marks with anything inside, this seat's context in
 it, and the knock of this seat's definition of today. No rule for what a wire keeps is defined here:
 statement 10 is said of any rule that meets a stated condition. Nothing is derived from the six inputs.
statement: in words. "Settled" is said of a state whose first ring one more step leaves as it is, in value.
 1. The feed-back of the first mark, as a wire of this context, is the builder's on the state underneath, and
    leaves every own cell as it was.
 2. A knock in this context is the builder's knock on the state underneath, and leaves every own cell as it
    was.
 3. From a settled state a knock leaves the ring settled, and the two output cells are turned a quarter: the
    first becomes the second turned over, and the second becomes the first.
 4. The six sides of any state, cell by cell.
 5. From a settled state with nothing at the own cells of the first mark and its two outputs: a knock turns
    the mark's side over, makes the first output's side the second's turned over and the second's the
    first's, and leaves the other three sides.
 6. So among such states a knock is one to one on the six sides.
 7. Among settled states, with anything at the own cells, a knock loses nothing: two states alike in value at
    every cell after it were alike in value at every cell before it.
 8. Yet it takes two settled states that differ in the first output's distinction to two that agree in it.
    The difference is carried to the second output.
 9. And it takes a settled state with the first output drawn, and the same state with that output only held,
    which differ in that output's distinction, to two states that agree in all six sides. The two still
    differ at that output's own cell.
 10. A knock holds no side. So under any rule that bills a way of redrawing states a place only where it
    changes that place's own cell, and under any rule that bills only where it holds that place's side, a
    knock keeps no record.
 11. The sides a knock can change are exactly those of the first mark and the first modulator's two outputs.
    That is what the rule on file bills a wire.
note: What it shows. Under a rule that bills only what is drawn, or way (a), a knock is free. From settled
 states it then loses nothing (statement 7): that is the form of pass 127, kept to settled states. But the
 typed form of record of the ruling of 2026-11-18 (row 100) is not met by a free knock even from settled
 states (statement 8): a quarter turn carries a difference from one output to the other, so no one
 distinction is kept apart. And between an output drawn and one only held, a free knock brings every side to
 agree (statement 9). So a free knock can stand with the ruling only if the ruling is read as losing
 nothing, on settled states; which reading is the author's to rule, since R4 is his. Under the rule on file
 a knock is billed three records where the outputs are only held (statement 11), and the ruling asks
 nothing of it. WHAT IT DOES NOT SHOW. That either rule is the right one. That states with the ring not
 settled are, or are not, states that count (this seat's file of earlier tonight is about those). Anything
 about the second modulator's knock, which is the same by symmetry and is not typed. What a wire keeps is
 the builder's definition and is not changed here. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_AKnockOfTheFirstModulatorInTheContextWithTheOutputsOnTheListItsFeedBackThenFourStepsOfItsRing
import Theorems.Thm_APFSib_with_two_modulators_four_outputs_on_the_list_in_the_world_of_marks_each_is_party_to_its_own_record_and_no_other_so_K1s_score_is_one_cost_times_one_by_the_worlds_supplied_clause
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses

set_option autoImplicit false

namespace APFSib.AKnockWithTheOutputsListed

open LawsOfForm APFMark.Inside APFSib.OutputsOnTheList APFSib.TheOutputsOnTheList

/-- **1. The feed-back of the first mark, as a wire of this context, is the builder's on the state underneath,
and leaves every own cell as it was.** -/
theorem the_first_marks_feed_back_in_this_context_is_the_builders_underneath_and_leaves_every_own_cell
    (z : APFMark.Listed.St (5, 17)) :
    underneath (runWire (5, 17) (feedBack twoModulatorsWithOutputsListed 0 0) z) =
        runWire twoModulators.dims (feedBack twoModulators 0 0) (underneath z) ∧
      (runWire (5, 17) (feedBack twoModulatorsWithOutputsListed 0 0) z).1 = z.1 := by
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · funext k
    fin_cases k <;> rfl
  · funext j
    fin_cases j <;> rfl
  · exact a_wire_that_redraws_every_listed_cell_as_it_is_leaves_every_own_cell_as_it_was (5, 17)
      (feedBack twoModulatorsWithOutputsListed 0 0) (fun _ => rfl) z

/-- **2. A knock in this context is the builder's knock on the state underneath, and leaves every own cell as
it was.** -/
theorem a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell
    (z : APFMark.Listed.St (5, 17)) :
    underneath (knockFirstListed z) = knockFirst (underneath z) ∧ (knockFirstListed z).1 = z.1 := by
  have hstep : ∀ (n : Nat) (y : APFMark.Listed.St (5, 17)),
      underneath ((runWire (5, 17) firstRingStepListed)^[n] y) =
          (runWire twoModulators.dims (firstRingWire firstCellIn))^[n] (underneath y) ∧
        ((runWire (5, 17) firstRingStepListed)^[n] y).1 = y.1 := by
    intro n
    induction n with
    | zero => exact fun y => ⟨rfl, rfl⟩
    | succ n ih =>
      intro y
      obtain ⟨h1, h2⟩ :=
        the_first_rings_step_as_a_wire_of_this_context_is_the_builders_step_underneath_and_leaves_every_own_cell
          y
      obtain ⟨i1, i2⟩ := ih (runWire (5, 17) firstRingStepListed y)
      exact ⟨i1.trans (congrArg ((runWire twoModulators.dims (firstRingWire firstCellIn))^[n]) h1),
        i2.trans h2⟩
  obtain ⟨f1, f2⟩ :=
    the_first_marks_feed_back_in_this_context_is_the_builders_underneath_and_leaves_every_own_cell z
  obtain ⟨g1, g2⟩ := hstep 4 (runWire (5, 17) (feedBack twoModulatorsWithOutputsListed 0 0) z)
  refine ⟨?_, ?_⟩
  · unfold knockFirstListed knockFirst
    rw [g1, f1]
  · unfold knockFirstListed
    rw [g2, f2]

/-- **3. From a settled state a knock leaves the ring settled and turns the two output cells a quarter.** -/
theorem from_a_settled_state_a_knock_leaves_the_ring_settled_and_turns_the_two_output_cells_a_quarter
    (z : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z)))) :
    APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath (knockFirstListed z)))) ∧
      value ((knockFirstListed z).2 (4 : Fin 18)) = !(value (z.2 (8 : Fin 18))) ∧
      value ((knockFirstListed z).2 (8 : Fin 18)) = value (z.2 (4 : Fin 18)) := by
  have e : firstOf (underneath (knockFirstListed z)) = knockIn cellIn (firstOf (underneath z)) := by
    rw [(a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).1]
    exact (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
      (underneath z)).1
  obtain ⟨h1, h2, h3⟩ :=
    with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs (firstOf (underneath z)) hz
  rw [← e] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **4. The six sides of any state, cell by cell.** -/
theorem the_six_sides_of_a_state_cell_by_cell (z : APFMark.Listed.St (5, 17)) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6) z =
        (value (z.1 (0 : Fin 6)) || !(value (z.2 (0 : Fin 18)))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6) z =
        (value (z.1 (1 : Fin 6)) || !(value (z.2 (9 : Fin 18)))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z =
        (value (z.1 (2 : Fin 6)) || value (z.2 (4 : Fin 18))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z =
        (value (z.1 (3 : Fin 6)) || value (z.2 (8 : Fin 18))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z =
        (value (z.1 (4 : Fin 6)) || value (z.2 (13 : Fin 18))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z =
        (value (z.1 (5 : Fin 6)) || value (z.2 (17 : Fin 18))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sideAt, cellReads, twoModulatorsWithOutputsListed, listedContent, eval]

/-- A knock turns the cell inside the first mark over. Used below. -/
theorem a_knock_turns_the_cell_inside_the_first_mark_over (z : APFMark.Listed.St (5, 17)) :
    value ((knockFirstListed z).2 (0 : Fin 18)) = !(value (z.2 (0 : Fin 18))) := by
  have e : firstOf (underneath (knockFirstListed z)) = knockIn cellIn (firstOf (underneath z)) := by
    rw [(a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).1]
    exact (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
      (underneath z)).1
  have h := congrArg Prod.fst (a_knock_given_the_cell_reads_as_the_archives_knock (firstOf (underneath z)))
  rw [← e] at h
  exact h

/-- **5. From a settled state with nothing at the own cells of the first mark and its two outputs, a knock
turns the mark's side over, quarter-turns the two outputs' sides, and leaves the other three sides.** -/
theorem from_a_settled_state_a_knock_turns_the_marks_side_over_and_the_two_outputs_sides_a_quarter
    (z : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))))
    (h0 : value (z.1 (0 : Fin 6)) = false) (h2 : value (z.1 (2 : Fin 6)) = false)
    (h3 : value (z.1 (3 : Fin 6)) = false) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6)
          (knockFirstListed z) =
        !(sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6) z) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6)
          (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6) z ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          (knockFirstListed z) =
        !(sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6)
          (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6)
          (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6)
          (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := the_six_sides_of_a_state_cell_by_cell z
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := the_six_sides_of_a_state_cell_by_cell (knockFirstListed z)
  have own := (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).2
  obtain ⟨_, q4, q8⟩ :=
    from_a_settled_state_a_knock_leaves_the_ring_settled_and_turns_the_two_output_cells_a_quarter z hz
  have c0 := a_knock_turns_the_cell_inside_the_first_mark_over z
  have c9 : (knockFirstListed z).2 (9 : Fin 18) = z.2 (9 : Fin 18) := rfl
  have c13 : (knockFirstListed z).2 (13 : Fin 18) = z.2 (13 : Fin 18) := rfl
  have c17 : (knockFirstListed z).2 (17 : Fin 18) = z.2 (17 : Fin 18) := rfl
  rw [own] at b0 b1 b2 b3 b4 b5
  rw [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, c0, q4, q8, c9, c13, c17, h0, h2, h3]
  simp

/-- **6. So among such states a knock is one to one on the six sides.** -/
theorem among_such_settled_states_a_knock_is_one_to_one_on_the_six_sides
    (z z' : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))))
    (hz' : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z'))))
    (h0 : value (z.1 (0 : Fin 6)) = false) (h2 : value (z.1 (2 : Fin 6)) = false)
    (h3 : value (z.1 (3 : Fin 6)) = false) (h0' : value (z'.1 (0 : Fin 6)) = false)
    (h2' : value (z'.1 (2 : Fin 6)) = false) (h3' : value (z'.1 (3 : Fin 6)) = false)
    (h : ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (knockFirstListed z')) :
    ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z' := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ :=
    from_a_settled_state_a_knock_turns_the_marks_side_over_and_the_two_outputs_sides_a_quarter z hz h0 h2 h3
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ :=
    from_a_settled_state_a_knock_turns_the_marks_side_over_and_the_two_outputs_sides_a_quarter z' hz' h0'
      h2' h3'
  have k0 := h 0
  have k1 := h 1
  have k2 := h 2
  have k3 := h 3
  have k4 := h 4
  have k5 := h 5
  rw [a0, b0] at k0
  rw [a1, b1] at k1
  rw [a2, b2] at k2
  rw [a3, b3] at k3
  rw [a4, b4] at k4
  rw [a5, b5] at k5
  intro i
  fin_cases i
  · exact Bool.not_inj k0
  · exact k1
  · exact k3
  · exact Bool.not_inj k2
  · exact k4
  · exact k5

/-- **7. Among settled states, with anything at the own cells, a knock loses nothing: two states alike in
value at every cell after it were alike in value at every cell before it.** -/
theorem among_settled_states_a_knock_loses_nothing
    (z z' : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))))
    (hz' : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z'))))
    (h1 : ∀ k : Fin 6, value ((knockFirstListed z).1 k) = value ((knockFirstListed z').1 k))
    (h2 : ∀ l : Fin 18, value ((knockFirstListed z).2 l) = value ((knockFirstListed z').2 l)) :
    (∀ k : Fin 6, value (z.1 k) = value (z'.1 k)) ∧ ∀ l : Fin 18, value (z.2 l) = value (z'.2 l) := by
  have kinj : ∀ r r' : APFPaper5.K1.SideAndRing.St, APFPaper5.K1.SideAndRing.held r →
      APFPaper5.K1.SideAndRing.held r' →
      APFPaper5.K1.SideAndRing.knock r = APFPaper5.K1.SideAndRing.knock r' → r = r' := by
    rintro ⟨a, s⟩ ⟨a', s'⟩ hs hs' hk
    rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a' s' hs' with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    revert hk <;> decide
  have e : ∀ y : APFMark.Listed.St (5, 17),
      readsCell (firstOf (underneath (knockFirstListed y))) =
        APFPaper5.K1.SideAndRing.knock (readsCell (firstOf (underneath y))) := by
    intro y
    rw [(a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell y).1,
      (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
        (underneath y)).1]
    exact a_knock_given_the_cell_reads_as_the_archives_knock (firstOf (underneath y))
  have hafter : readsCell (firstOf (underneath (knockFirstListed z))) =
      readsCell (firstOf (underneath (knockFirstListed z'))) :=
    Prod.ext (h2 (0 : Fin 18)) (funext fun k => h2 ⟨k.val + 1, by omega⟩)
  rw [e z, e z'] at hafter
  have hr := kinj _ _ hz hz' hafter
  refine ⟨fun k => ?_, fun l => ?_⟩
  · have := h1 k
    rwa [(a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).2,
      (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z').2] at this
  · fin_cases l <;>
      first
        | exact congrArg Prod.fst hr
        | exact congrFun (congrArg Prod.snd hr) (0 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (1 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (2 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (3 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (4 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (5 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (6 : Fin 8)
        | exact congrFun (congrArg Prod.snd hr) (7 : Fin 8)
        | exact h2 (9 : Fin 18)
        | exact h2 (10 : Fin 18)
        | exact h2 (11 : Fin 18)
        | exact h2 (12 : Fin 18)
        | exact h2 (13 : Fin 18)
        | exact h2 (14 : Fin 18)
        | exact h2 (15 : Fin 18)
        | exact h2 (16 : Fin 18)
        | exact h2 (17 : Fin 18)

/-- **8. Yet it takes two settled states that differ in the first output's distinction to two that agree in
it; the difference is carried to the second output.** The first state: the cell inside the first mark and
cells 3, 6 and 7 marked. The second: cells 1, 4 and 7 marked. -/
theorem yet_a_knock_takes_two_settled_states_that_differ_in_the_first_outputs_distinction_to_two_that_agree_in_it :
    APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath
        ((fun _ => Form.blank,
          fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17))))) ∧
      APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath
        ((fun _ => Form.blank,
          fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17))))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          ((fun _ => Form.blank,
            fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17)) ≠
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          ((fun _ => Form.blank,
            fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17)) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          (knockFirstListed ((fun _ => Form.blank,
            fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          (knockFirstListed ((fun _ => Form.blank,
            fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6)
          (knockFirstListed ((fun _ => Form.blank,
            fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) ≠
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6)
          (knockFirstListed ((fun _ => Form.blank,
            fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl
  · show eightStep _ _ = _
    funext i
    fin_cases i <;> rfl

/-- **9. And it takes a settled state with the first output drawn, and the same state with that output only
held, which differ in that output's distinction, to two states that agree in all six sides. The two still
differ at that output's own cell.** -/
theorem and_a_knock_brings_a_drawn_output_and_one_only_held_to_agree_in_every_side :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          ((fun k => if k.val = 2 then marked else Form.blank,
            fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17)) ≠
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6)
          ((fun _ => Form.blank,
            fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
            APFMark.Listed.St (5, 17)) ∧
      (∀ i : Fin 6,
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            (knockFirstListed ((fun k => if k.val = 2 then marked else Form.blank,
              fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            (knockFirstListed ((fun _ => Form.blank,
              fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
              APFMark.Listed.St (5, 17)))) ∧
      value ((knockFirstListed ((fun k => if k.val = 2 then marked else Form.blank,
          fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17))).1 (2 : Fin 6)) ≠
        value ((knockFirstListed ((fun _ => Form.blank,
          fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17))).1 (2 : Fin 6)) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **10. A knock holds no side: from the state with nothing drawn and from the state with every cell off the
list marked, it leaves each of the six sides different.** -/
theorem a_knock_holds_the_side_of_no_place :
    ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (knockFirstListed ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (5, 17))) ≠
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (knockFirstListed ((fun _ => Form.blank, fun _ => marked) : APFMark.Listed.St (5, 17))) := by
  decide

/-- **10. So under any rule that bills a way of redrawing states a place only where it changes that place's
own cell, and under any rule that bills only where it holds that place's side, a knock keeps no record.** -/
theorem so_under_a_rule_that_bills_only_what_is_drawn_or_only_what_is_held_a_knock_keeps_no_record
    (kept : (APFMark.Listed.St (5, 17) → APFMark.Listed.St (5, 17)) → Set (Fin 6))
    (hrule : (∀ f i, i ∈ kept f →
        ∃ z : APFMark.Listed.St (5, 17), value ((f z).1 i) ≠ value (z.1 i)) ∨
      (∀ f i, i ∈ kept f → ∀ z z' : APFMark.Listed.St (5, 17),
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i (f z) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i (f z'))) :
    kept knockFirstListed = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  rcases hrule with h | h
  · obtain ⟨z, hz⟩ := h knockFirstListed i hi
    exact hz (by
      rw [(a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).2])
  · exact a_knock_holds_the_side_of_no_place i (h knockFirstListed i hi _ _)

/-- **11. The sides a knock can change are exactly those of the first mark and the first modulator's two
outputs.** That is what the rule on file bills a wire. -/
theorem the_sides_a_knock_can_change_are_those_of_the_first_mark_and_its_two_outputs :
    canChangeSide twoModulatorsWithOutputsListed knockFirstListed = {0, 2, 3} := by
  have same : ∀ z : APFMark.Listed.St (5, 17),
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6)
            (knockFirstListed z) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6) z ∧
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6)
            (knockFirstListed z) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z ∧
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6)
            (knockFirstListed z) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z := by
    intro z
    obtain ⟨_, a1, _, _, a4, a5⟩ := the_six_sides_of_a_state_cell_by_cell z
    obtain ⟨_, b1, _, _, b4, b5⟩ := the_six_sides_of_a_state_cell_by_cell (knockFirstListed z)
    have own := (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).2
    have c9 : (knockFirstListed z).2 (9 : Fin 18) = z.2 (9 : Fin 18) := rfl
    have c13 : (knockFirstListed z).2 (13 : Fin 18) = z.2 (13 : Fin 18) := rfl
    have c17 : (knockFirstListed z).2 (17 : Fin 18) = z.2 (17 : Fin 18) := rfl
    rw [own] at b1 b4 b5
    rw [a1, a4, a5, b1, b4, b5, c9, c13, c17]
    exact ⟨rfl, rfl, rfl⟩
  ext i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨s1, s4, s5⟩ := same z
    fin_cases i
    · exact Or.inl rfl
    · exact absurd s1 hz
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd s4 hz
    · exact absurd s5 hz
  · rintro (rfl | rfl | rfl)
    · exact ⟨((fun _ => Form.blank,
          fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17)), by decide⟩
    · exact ⟨((fun _ => Form.blank,
          fun j => if j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17)), by decide⟩
    · exact ⟨((fun _ => Form.blank,
          fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 7 then marked else Form.blank) :
          APFMark.Listed.St (5, 17)), by decide⟩

end APFSib.AKnockWithTheOutputsListed
