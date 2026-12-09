/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_in_the_world_of_marks_the_rings_step_keeps_no_record_and_erases_the_feed_back_erases_nothing_and_under_way_a_a_knock_would_keep_no_record_and_erase
title: The check of the author's ruling of 2026-11-18 14:37 HST (a process that keeps no record erases nothing held) against the world of marks in word form, the world of record's marks half, in the modulator's context. As the world stands, one step of Spencer-Brown's ring, and a wire that blanks a ring cell, keep no record and take two states with different profiles to states with one. The feed-back, the mark's re-entry, erases nothing. A knock, the feed-back then four steps of the ring, takes two states with different profiles to states with one; as the world stands it keeps its place's record, but under way (a) it would keep none
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 07:40 Pacific: "Yes on the tee up, let's check 11-18 first and
 proceed if there is no issue". This seat's tee-up on sentence 11 of B06 (07:33). The ruling of 2026-11-18 14:37
 HST and its typing NoFreeWordErases (pass 127 of the pull-back seat): a closed word that keeps no record does not
 take two states with different continuation profiles to states with one. The world of marks in word form:
 keptFrag, InClass, what_a_wire_keeps and two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_
 every_cell. The builder's pass 211 (a knock keeps exactly the record of its place) and pass 271 (row 90: a knock
 holds no side). The ring is the archive's eightStep, as typed in ringWireIn.
status: Theorems about the SUPPLIED world of marks in word form. No declared input is used. Way (a) is not typed
 as a definition here; its consequence is put in words.
statement: in words. In the modulator's context (one place, the cell inside its mark, and eight ring cells off
 the list); a state's profile is what can follow it, which is fixed by the values of all its cells:
 1. One step of the ring changes no place's side, so it keeps no record. It takes the state with only the seventh
    ring cell marked, and the state with the sixth and seventh marked, to two states with one profile, though the
    two had different profiles.
 2. The wire that redraws the first ring cell blank, and every other cell as it is, changes no place's side, so it
    keeps no record. It takes the state with nothing drawn, and the state with only that cell marked, to one
    state, though the two had different profiles.
 3. The feed-back of the place, the mark's re-entry, erases nothing: two states whose images have one profile
    have one profile.
 4. A knock takes the state with nothing drawn, and the state with only the last ring cell marked, to two states
    with one profile, though the two had different profiles.
 SO, in words: as the world stands, the ruling of 11-18 as pass 127 types it fails in the world of marks, by 1
 and 2. That does not turn on sentence 11 of B06. A knock keeps its place's record (pass 211), so the ruling asks
 nothing of it. Under way (a) a knock holds no side (row 90), so it would keep no record, and by 4 it would be a
 process that keeps no record and erases. The coupled step's two knocks would be the same. What erases is the
 ring, not the re-entry, by 3.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This is evidence for the author's
 check; it rules nothing. The values of the computed states are found in the kernel by decide.
-/
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side

set_option autoImplicit false
open LawsOfForm APFMark.Words
open APFMark.Inside (Wire runWire drawCell cellReads sideAt canChangeSide modulator knockIn cellIn ringWireIn
  feedBack)

namespace APFSib.ErasingCheck

/-- 1. One step of the ring changes no place's side. -/
theorem a_step_of_the_ring_changes_no_side (z : APFMark.Inside.St modulator) :
    sideAt modulator.dims modulator.content 0 (runWire modulator.dims (ringWireIn cellIn) z) =
      sideAt modulator.dims modulator.content 0 z := rfl

/-- 1. So it keeps no record. -/
theorem a_step_of_the_ring_keeps_no_record :
    keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn cellIn)) = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  obtain ⟨z, hz⟩ := (what_a_wire_keeps modulator (ringWireIn cellIn) i).mp hi
  fin_cases i
  exact hz (a_step_of_the_ring_changes_no_side z)

/-- 1. It takes two states with different profiles to two states with one profile. -/
theorem a_step_of_the_ring_takes_two_states_with_different_profiles_to_states_with_one :
    InClass modulator ((fun _ => Form.blank, fun j => if j = 7 then marked else Form.blank) :
        APFMark.Inside.St modulator) ≠
      InClass modulator ((fun _ => Form.blank, fun j => if j = 6 ∨ j = 7 then marked else Form.blank) :
        APFMark.Inside.St modulator) ∧
    InClass modulator (runWire modulator.dims (ringWireIn cellIn)
        ((fun _ => Form.blank, fun j => if j = 7 then marked else Form.blank) : APFMark.Inside.St modulator)) =
      InClass modulator (runWire modulator.dims (ringWireIn cellIn)
        ((fun _ => Form.blank, fun j => if j = 6 ∨ j = 7 then marked else Form.blank) :
          APFMark.Inside.St modulator)) := by
  constructor
  · intro h
    have h2 :=
      ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell modulator _ _).mp h).2 6
    exact absurd h2 (by decide)
  · rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
    exact ⟨by decide, by decide⟩

/-- 2. The wire that redraws the first ring cell blank changes no place's side. -/
theorem the_wire_that_blanks_the_first_ring_cell_changes_no_side (z : APFMark.Inside.St modulator) :
    sideAt modulator.dims modulator.content 0
        (runWire modulator.dims ((fun k => Expr.var k.val), fun l =>
          if l = 1 then Expr.blank else Expr.var (modulator.dims.1 + 1 + l.val)) z) =
      sideAt modulator.dims modulator.content 0 z := rfl

/-- 2. So it keeps no record. -/
theorem the_wire_that_blanks_the_first_ring_cell_keeps_no_record :
    keptFrag modulator modulator modulator (Fr.wire modulator ((fun k => Expr.var k.val), fun l =>
      if l = 1 then Expr.blank else Expr.var (modulator.dims.1 + 1 + l.val))) = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  rw [what_a_wire_keeps]
  rintro ⟨z, hz⟩
  fin_cases i
  exact hz (the_wire_that_blanks_the_first_ring_cell_changes_no_side z)

/-- 2. It takes the state with nothing drawn, and the state with only the first ring cell marked, to one
state. -/
theorem the_wire_that_blanks_the_first_ring_cell_takes_two_states_to_one :
    runWire modulator.dims ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (modulator.dims.1 + 1 + l.val))
        ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St modulator) =
      runWire modulator.dims ((fun k => Expr.var k.val), fun l =>
        if l = 1 then Expr.blank else Expr.var (modulator.dims.1 + 1 + l.val))
        ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) : APFMark.Inside.St modulator) := by
  decide

/-- 2. Those two states have different profiles. -/
theorem the_two_states_have_different_profiles :
    InClass modulator ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St modulator) ≠
      InClass modulator ((fun _ => Form.blank, fun j => if j = 1 then marked else Form.blank) :
        APFMark.Inside.St modulator) := by
  intro h
  have h2 := ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell modulator _ _).mp h).2 1
  exact absurd h2 (by decide)

/-- 3. The feed-back, the mark's re-entry, erases nothing. -/
theorem the_feed_back_erases_nothing (x y : APFMark.Inside.St modulator)
    (h : InClass modulator (runWire modulator.dims (feedBack modulator 0 0) x) =
      InClass modulator (runWire modulator.dims (feedBack modulator 0 0) y)) :
    InClass modulator x = InClass modulator y := by
  rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i
    exact h1 0
  · fin_cases j
    · have e' : (!value (x.2 0)) = !value (y.2 0) := h2 0
      simpa using e'
    all_goals first
      | exact h2 1 | exact h2 2 | exact h2 3 | exact h2 4 | exact h2 5 | exact h2 6 | exact h2 7 | exact h2 8

/-- 4. A knock takes two states with different profiles to two states with one profile. -/
theorem a_knock_takes_two_states_with_different_profiles_to_states_with_one :
    InClass modulator ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St modulator) ≠
      InClass modulator ((fun _ => Form.blank, fun j => if j = 8 then marked else Form.blank) :
        APFMark.Inside.St modulator) ∧
    InClass modulator (knockIn cellIn ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St modulator)) =
      InClass modulator (knockIn cellIn ((fun _ => Form.blank, fun j => if j = 8 then marked else Form.blank) :
        APFMark.Inside.St modulator)) := by
  constructor
  · intro h
    have h2 :=
      ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell modulator _ _).mp h).2 8
    exact absurd h2 (by decide)
  · rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
    exact ⟨by decide, by decide⟩

/-- The check, joined: the ring's step keeps no record and erases; the feed-back erases nothing; a knock erases. -/
theorem in_the_world_of_marks_the_ring_keeps_no_record_and_erases_the_re_entry_erases_nothing_and_a_knock_erases :
    (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn cellIn)) = ∅ ∧
      InClass modulator ((fun _ => Form.blank, fun j => if j = 7 then marked else Form.blank) :
          APFMark.Inside.St modulator) ≠
        InClass modulator ((fun _ => Form.blank, fun j => if j = 6 ∨ j = 7 then marked else Form.blank) :
          APFMark.Inside.St modulator) ∧
      InClass modulator (runWire modulator.dims (ringWireIn cellIn)
          ((fun _ => Form.blank, fun j => if j = 7 then marked else Form.blank) : APFMark.Inside.St modulator)) =
        InClass modulator (runWire modulator.dims (ringWireIn cellIn)
          ((fun _ => Form.blank, fun j => if j = 6 ∨ j = 7 then marked else Form.blank) :
            APFMark.Inside.St modulator))) ∧
    (∀ x y : APFMark.Inside.St modulator,
      InClass modulator (runWire modulator.dims (feedBack modulator 0 0) x) =
        InClass modulator (runWire modulator.dims (feedBack modulator 0 0) y) →
      InClass modulator x = InClass modulator y) ∧
    (InClass modulator ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St modulator) ≠
      InClass modulator ((fun _ => Form.blank, fun j => if j = 8 then marked else Form.blank) :
        APFMark.Inside.St modulator) ∧
    InClass modulator (knockIn cellIn ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St modulator)) =
      InClass modulator (knockIn cellIn ((fun _ => Form.blank, fun j => if j = 8 then marked else Form.blank) :
        APFMark.Inside.St modulator))) :=
  ⟨⟨a_step_of_the_ring_keeps_no_record,
      a_step_of_the_ring_takes_two_states_with_different_profiles_to_states_with_one⟩,
    the_feed_back_erases_nothing, a_knock_takes_two_states_with_different_profiles_to_states_with_one⟩

end APFSib.ErasingCheck
