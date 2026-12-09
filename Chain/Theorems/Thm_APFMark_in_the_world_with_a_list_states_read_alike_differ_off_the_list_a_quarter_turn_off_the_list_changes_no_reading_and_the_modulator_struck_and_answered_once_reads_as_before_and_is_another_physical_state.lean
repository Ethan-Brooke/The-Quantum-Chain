/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_in_the_world_with_a_list_states_read_alike_differ_off_the_list_a_quarter_turn_off_the_list_changes_no_reading_and_the_modulator_struck_and_answered_once_reads_as_before_and_is_another_physical_state
title: In the world with a list, which meets the declared forms: states that every distinction reads alike can be told apart by what can follow; whatever is done off the list changes no reading; a quarter turn of two places off the list takes the physical state round in four and no fewer; and with Spencer-Brown's ring off the list, a state struck and answered once reads as before in every distinction and is another physical state, and struck and answered twice it is back. Also, in the world of pass 197: a protocol draws the distinction of a carried place exactly when it holds its side against the crossings
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:54 Pacific time ("Let’s do that and continue to use this
 opportunity to derive any inputs and definitions"). A direction. No ruling.
 CONSULTED FIRST. FOUNDATION_INPUTS revision 2026-11-20.2, B02, the reading as scoped on 2026-11-18:
 "potential states that every distinction of the context reads alike are recorded alike. They may
 differ in what they hold unrecorded. Then what can follow them tells them apart, and no side does."
 Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_... (pass 189): there and back
 on a side and its ring. Thm_APFMark_Spencer_Browns_modulator_drawn_... (pass 199) for settling as
 drawn. Thm_APFMark_places_that_read_one_another_... (pass 200) for the quarter turn of a pair of
 places. Thm_APFPaper5_K1_the_assembly_of_pass_190_... (pass 199) for Part 4.
status: every theorem is said of SUPPLIED data: the world with a list of this pass, the ring supplied
 as off the list and as reading the side, and for Part 4 the world of pass 197 with the crossings
 supplied as the perturbations. The forms are met on those data and certify nothing about the physical
 inputs. Nothing here follows from the declared forms.
statement: PART 1. Every distinction reads two states alike exactly when they agree at every listed
 place; two states that every distinction reads alike can be told apart by what can follow. PART 2.
 Whatever is done off the list changes no reading and leaves every listed place as drawn; it can change
 the physical state; what is done off the list leaves the physical state exactly when the places off
 the list read as before; a quarter turn of two places off the list: four leave the physical state, one,
 two and three do not. PART 3. The modulator with its side on the list: what a settled state reads; a
 strike reads as a knock; the answer of a protocol that keeps the side; struck and answered reads as
 there and back; two states of that context are one physical state exactly when they read alike; a
 state with the side marked and the ring settled exists; struck and answered once every distinction
 reads as before and the physical state is another, and twice it is back; the occupant that carries
 the side sits at every state with the side marked. PART 4. In the world of pass
 197 a protocol draws the distinction of a carried place exactly when it holds its side against the
 crossings.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_WhatIsDoneOffTheListAndTheModulatorWithItsSideOnTheList
import Theorems.Thm_APFMark_the_world_with_a_list_meets_the_declared_forms_costs_add_on_the_list_and_A2_keeps_exactly_what_the_occupant_carries
import Theorems.Thm_APFMark_places_that_read_one_another_every_hold_step_of_K1_is_drawn_by_a_wire_the_quarter_turn_comes_round_in_four_on_every_row_and_Spencer_Browns_knock_is_a_crossing_and_four_steps_of_one_wire
import Theorems.Thm_APFMark_Spencer_Browns_modulator_drawn_on_a_row_of_nine_places_reads_as_the_archives_one_knock_is_one_quarter_turn_of_its_two_outputs_four_knocks_put_every_reading_back_and_the_marks_drawn_count_the_knocks
import Theorems.Thm_APFPaper5_K1_the_assembly_of_pass_190_needs_the_hinge_of_one_distinction_only_and_the_weaker_reading_and_in_the_world_of_several_places_every_one_of_its_hypotheses_is_proved

set_option autoImplicit false

namespace APFMark.Listed

open LawsOfForm
open APFMark.Places (Row Proc)

/-! ## Part 1. States that every distinction reads alike -/

/-- Every distinction reads two states alike exactly when they agree in value at every listed place. -/
theorem every_distinction_reads_two_states_alike_exactly_when_they_agree_at_every_listed_place
    (g : Nat × Nat) (z z' : St g) :
    (∀ d : Dist g, d.val z = d.val z') ↔ ∀ i, value (z.1 i) = value (z'.1 i) := by
  constructor
  · intro h i
    exact h (dd g i)
  · intro h d
    have e := a_distinction_reads_the_value_at_its_place g d
    have e1 : d.val z = value (z.1 (placeOf g d)) := congrFun e z
    have e2 : d.val z' = value (z'.1 (placeOf g d)) := congrFun e z'
    rw [e1, e2]
    exact h _

/-- Two states that every distinction of the context reads alike can be told apart by what can follow.
B02's reading as scoped on 2026-11-18 is met with room: states read alike differ in what they hold off
the list. -/
theorem two_states_that_every_distinction_reads_alike_can_be_told_apart_by_what_can_follow
    (g : Nat × Nat) :
    ∃ z z' : St g, (∀ d : Dist g, d.val z = d.val z') ∧ follows g z ≠ follows g z' := by
  refine ⟨((fun _ => Form.blank, fun _ => marked) : St g),
    ((fun _ => Form.blank, fun _ => Form.blank) : St g), ?_, ?_⟩
  · exact (every_distinction_reads_two_states_alike_exactly_when_they_agree_at_every_listed_place g
      _ _).mpr (fun _ => rfl)
  · intro h
    have h2 := ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place g
      _ _).mp h).2 0
    have h3 : value marked = value Form.blank := h2
    exact absurd h3 (by decide)

/-! ## Part 2. What is done off the list -/

/-- Whatever is done off the list changes no reading of the context. -/
theorem whatever_is_done_off_the_list_changes_no_reading (g : Nat × Nat)
    (f : Row g.2 → Row g.2) (z : St g) (d : Dist g) : d.val (offList g f z) = d.val z := by
  have e := a_distinction_reads_the_value_at_its_place g d
  have e1 : d.val (offList g f z) = value ((offList g f z).1 (placeOf g d)) := congrFun e _
  have e2 : d.val z = value (z.1 (placeOf g d)) := congrFun e z
  rw [e1, e2]
  rfl

/-- What is done off the list leaves every listed place as drawn: it changes no side on the list. -/
theorem what_is_done_off_the_list_leaves_every_listed_place_as_drawn (g : Nat × Nat)
    (f : Row g.2 → Row g.2) (z : St g) : (offList g f z).1 = z.1 := rfl

/-- What is done off the list can change the physical state. -/
theorem what_is_done_off_the_list_can_change_the_physical_state (g : Nat × Nat) :
    ∃ (f : Row g.2 → Row g.2) (z : St g), follows g (offList g f z) ≠ follows g z := by
  refine ⟨fun _ _ => Form.blank, ((fun _ => Form.blank, fun _ => marked) : St g), ?_⟩
  intro h
  have h2 := ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place g
    _ _).mp h).2 0
  have h3 : value Form.blank = value marked := h2
  exact absurd h3 (by decide)

/-- What is done off the list leaves the physical state exactly when the places off the list read as
before. -/
theorem what_is_done_off_the_list_leaves_the_physical_state_exactly_when_off_the_list_reads_as_before
    (g : Nat × Nat) (f : Row g.2 → Row g.2) (z : St g) :
    follows g (offList g f z) = follows g z ↔
      (fun j => value (f z.2 j)) = fun j => value (z.2 j) := by
  rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place]
  constructor
  · rintro ⟨_, h2⟩
    exact funext h2
  · intro h
    exact ⟨fun _ => rfl, congrFun h⟩

/-- Four quarter turns of two places off the list leave the physical state. -/
theorem four_quarter_turns_off_the_list_leave_the_physical_state (g : Nat × Nat)
    (i k : Fin (g.2 + 1)) (hne : i ≠ k) (z : St g) :
    follows g (offList g (fun u => APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)
      (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)
        (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)
          (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k) u)))) z) =
      follows g z :=
  (what_is_done_off_the_list_leaves_the_physical_state_exactly_when_off_the_list_reads_as_before g
    _ z).mpr (APFMark.Places.four_quarter_turns_read_as_before g.2 i k hne z.2)

/-- One quarter turn of two places off the list does not leave the physical state. -/
theorem one_quarter_turn_off_the_list_does_not_leave_the_physical_state (g : Nat × Nat)
    (i k : Fin (g.2 + 1)) (hne : i ≠ k) (z : St g) :
    follows g (offList g (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)) z) ≠
      follows g z :=
  fun h => APFMark.Places.one_quarter_turn_does_not_read_as_before g.2 i k hne z.2
    ((what_is_done_off_the_list_leaves_the_physical_state_exactly_when_off_the_list_reads_as_before
      g _ z).mp h)

/-- Two quarter turns of two places off the list do not leave the physical state. -/
theorem two_quarter_turns_off_the_list_do_not_leave_the_physical_state (g : Nat × Nat)
    (i k : Fin (g.2 + 1)) (hne : i ≠ k) (z : St g) :
    follows g (offList g (fun u => APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)
      (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k) u)) z) ≠ follows g z :=
  fun h => APFMark.Places.two_quarter_turns_never_read_as_before g.2 i k hne z.2
    ((what_is_done_off_the_list_leaves_the_physical_state_exactly_when_off_the_list_reads_as_before
      g _ z).mp h)

/-- Three quarter turns of two places off the list do not leave the physical state. So off the list
the physical state goes round in four and in no fewer, while every reading of the context stays. -/
theorem three_quarter_turns_off_the_list_do_not_leave_the_physical_state (g : Nat × Nat)
    (i k : Fin (g.2 + 1)) (hne : i ≠ k) (z : St g) :
    follows g (offList g (fun u => APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)
      (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k)
        (APFMark.Places.runWire g.2 (APFMark.Places.quarterWire g.2 i k) u))) z) ≠ follows g z :=
  fun h => APFMark.Places.three_quarter_turns_do_not_read_as_before g.2 i k hne z.2
    ((what_is_done_off_the_list_leaves_the_physical_state_exactly_when_off_the_list_reads_as_before
      g _ z).mp h)

/-! ## Part 3. The modulator with its side on the list and its ring off it -/

/-- What a settled state reads: the side as it was, and the ring settled on it. -/
theorem what_a_settled_state_reads (z : St (0, 7)) :
    sideAndRingAt (settleOff z) =
      (value (z.1 0), settle eightStep (value (z.1 0)) 4 (fun j => value (z.2 j))) := by
  show (value (z.1 0), fun j => value (APFMark.Places.settleDrawn (z.1 0) 4 z.2 j)) = _
  rw [APFMark.Places.settling_as_drawn_reads_as_the_archives_settling]

/-- A strike reads as a knock of pass 189. -/
theorem a_strike_reads_as_a_knock (z : St (0, 7)) :
    sideAndRingAt (strike z) = APFPaper5.K1.SideAndRing.knock (sideAndRingAt z) :=
  what_a_settled_state_reads (fun _ => Form.cross (z.1 0), z.2)

/-- The answer of a protocol that keeps the record of the side reads as the side marked and the ring
settled on it. -/
theorem the_answer_of_a_protocol_that_keeps_the_side_reads_as_the_side_marked_and_the_ring_settled
    (p : Pr (0, 7)) (hp : 0 ∈ kept (0, 7) p) (z : St (0, 7)) :
    sideAndRingAt (answer p z) = (true, settle eightStep true 4 (fun j => value (z.2 j))) := by
  have h : sideAndRingAt (answer p z) =
      (value (fill (p.val.1 0) (z.1 0)),
        settle eightStep (value (fill (p.val.1 0) (z.1 0))) 4 (fun j => value (z.2 j))) :=
    what_a_settled_state_reads (fun i => fill (p.val.1 i) (z.1 i), z.2)
  have hv : value (fill (p.val.1 0) (z.1 0)) = true :=
    where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given (0, 7) p 0 hp (z.1 0)
  rw [hv] at h
  exact h

/-- Struck and answered, a state with the side marked reads as there and back of pass 189. -/
theorem struck_and_answered_a_state_with_the_side_marked_reads_as_there_and_back
    (p : Pr (0, 7)) (hp : 0 ∈ kept (0, 7) p) (z : St (0, 7)) (hs : value (z.1 0) = true) :
    sideAndRingAt (answer p (strike z)) =
      APFPaper5.K1.SideAndRing.thereAndBack (sideAndRingAt z) := by
  rw [the_answer_of_a_protocol_that_keeps_the_side_reads_as_the_side_marked_and_the_ring_settled p
    hp (strike z)]
  have h2 : (fun j => value ((strike z).2 j)) =
      (APFPaper5.K1.SideAndRing.knock (sideAndRingAt z)).2 :=
    congrArg Prod.snd (a_strike_reads_as_a_knock z)
  rw [h2]
  show (true, settle eightStep true 4 (APFPaper5.K1.SideAndRing.knock (sideAndRingAt z)).2) =
    ((sideAndRingAt z).1,
      settle eightStep (sideAndRingAt z).1 4 (APFPaper5.K1.SideAndRing.knock (sideAndRingAt z)).2)
  have h1 : (sideAndRingAt z).1 = true := hs
  rw [h1]

/-- Two states of the modulator's context are one physical state exactly when they read alike as a
side and a ring. -/
theorem two_states_of_the_modulators_context_are_one_physical_state_exactly_when_they_read_alike
    (z z' : St (0, 7)) :
    follows (0, 7) z = follows (0, 7) z' ↔ sideAndRingAt z = sideAndRingAt z' := by
  rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (h1 0) (funext h2)
  · intro h
    refine ⟨fun i => ?_, fun j => congrFun (congrArg Prod.snd h) j⟩
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    exact congrArg Prod.fst h

/-- A state with the side marked and the ring settled on it exists. -/
theorem a_state_with_the_side_marked_and_the_ring_settled_on_it_exists :
    ∃ z : St (0, 7), value (z.1 0) = true ∧ APFPaper5.K1.SideAndRing.held (sideAndRingAt z) := by
  refine ⟨((fun _ => marked,
    fun j => normal ((![false, false, true, false, false, true, true, false] : Fin 8 → Bool) j)) :
      St (0, 7)), rfl, ?_⟩
  have e : sideAndRingAt ((fun _ => marked,
      fun j => normal ((![false, false, true, false, false, true, true, false] : Fin 8 → Bool) j)) :
        St (0, 7)) = (true, ![false, false, true, false, false, true, true, false]) := by
    refine Prod.ext rfl (funext fun j => ?_)
    exact APFPaper5.K1.a_simple_form_reads_as_it_is_named _
  rw [e]
  exact APFPaper5.K1.the_four_are_held.2.2.1

/-- With the ring off the list: a state with the side marked and the ring settled, struck and answered
once by a protocol that keeps the record of the side, reads as before in every distinction of the
context and is another physical state; struck and answered twice, it is the same physical state. -/
theorem struck_and_answered_once_every_distinction_reads_as_before_and_the_physical_state_is_another_and_twice_it_is_back
    (p : Pr (0, 7)) (hp : 0 ∈ kept (0, 7) p) (z : St (0, 7)) (hs : value (z.1 0) = true)
    (hz : APFPaper5.K1.SideAndRing.held (sideAndRingAt z)) :
    (∀ d : Dist (0, 7), d.val (answer p (strike z)) = d.val z) ∧
      follows (0, 7) (answer p (strike z)) ≠ follows (0, 7) z ∧
      follows (0, 7) (answer p (strike (answer p (strike z)))) = follows (0, 7) z := by
  have e1 := struck_and_answered_a_state_with_the_side_marked_reads_as_there_and_back p hp z hs
  obtain ⟨_, _, b0, _, _, bne, bback⟩ :=
    APFPaper5.K1.with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over
      (sideAndRingAt z) hz
  have hs1 : value ((answer p (strike z)).1 0) = true :=
    (congrArg Prod.fst e1).trans (b0.trans hs)
  have e2 := struck_and_answered_a_state_with_the_side_marked_reads_as_there_and_back p hp
    (answer p (strike z)) hs1
  refine ⟨?_, ?_, ?_⟩
  · apply
      (every_distinction_reads_two_states_alike_exactly_when_they_agree_at_every_listed_place (0, 7)
        _ _).mpr
    intro i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi, hs1, hs]
  · intro h
    apply bne
    rw [← e1]
    exact
      (two_states_of_the_modulators_context_are_one_physical_state_exactly_when_they_read_alike _
        _).mp h
  · apply
      (two_states_of_the_modulators_context_are_one_physical_state_exactly_when_they_read_alike _
        _).mpr
    rw [e2, e1]
    exact bback

/-- The occupant that carries the side sits at every state with the side marked, whatever the ring
reads: its alignment there is one of the alignments on which the forms were checked. -/
theorem the_occupant_that_carries_the_side_sits_at_every_state_with_the_side_marked
    (z : St (0, 7)) (hs : value (z.1 0) = true) :
    (∃ o ∈ actualJoint each_distinction_is_fixed_by_what_can_follow,
        o = ⟨(0, 7), alignOf each_distinction_is_fixed_by_what_can_follow (0, 7) Finset.univ z.2⟩) ∧
      (alignOf each_distinction_is_fixed_by_what_can_follow (0, 7) Finset.univ z.2).carrier =
        APFB01.physicalClass (follows (0, 7)) z := by
  refine ⟨⟨_, ⟨(0, 7), Finset.univ, z.2, rfl⟩, rfl⟩, Quot.sound ?_⟩
  apply (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place (0, 7) _
    _).mpr
  refine ⟨fun i => ?_, fun _ => rfl⟩
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi, hs]
  rfl

end APFMark.Listed

namespace APFMark.Places
open LawsOfForm APFPaper1.Enforce

/-! ## Part 4. In the world of pass 197: drawn exactly when held -/

/-- In the world of several places a protocol draws the distinction of a carried place exactly when it
holds its side on all that is held against the crossings at the carried places. The third clause of
B02's declared form (some protocol maintains a sufficient set of records and uses it) and the words of
Paper 1 (maintaining against perturbations) pick out the same protocols there. -/
theorem in_the_world_of_several_places_a_protocol_draws_the_distinction_of_a_carried_place_exactly_when_it_holds_its_side
    (g : Nat) (H : Finset (Fin (g + 1))) (i : Fin (g + 1)) (hi : i ∈ H) (q : Pr g) :
    DrawsOne (maint g) (suff g) (uses g) q (dd g i) ↔
      MaintainsAgainst (crossingsAt g H) (heldAt g H) (reads g (dd g i)) (answered g q) := by
  constructor
  · intro h
    have h1 := Set.singleton_subset_iff.mp
      ((in_the_world_of_several_places_a_distinction_is_drawn_exactly_when_its_record_is_kept g q
        (dd g i)).mp h)
    have hk : i ∈ kept g q := by
      have h2 : placeOf g (dd g i) ∈ kept g q := Finset.mem_coe.mp h1
      rwa [the_distinction_of_a_place_has_that_place] at h2
    intro t ht x hx
    obtain ⟨k, _, e⟩ := ht
    exact a_protocol_that_keeps_the_record_of_a_carried_place_holds_its_side g H q i hi hk t
      ⟨k, Finset.mem_univ k, e⟩ x hx
  · exact in_the_world_of_several_places_to_hold_the_side_of_a_carried_place_is_to_draw_it g H i hi
      q

end APFMark.Places
