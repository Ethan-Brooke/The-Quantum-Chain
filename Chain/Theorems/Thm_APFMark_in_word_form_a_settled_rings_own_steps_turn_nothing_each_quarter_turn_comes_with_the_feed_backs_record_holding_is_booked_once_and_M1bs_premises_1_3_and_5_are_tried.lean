/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_in_word_form_a_settled_rings_own_steps_turn_nothing_each_quarter_turn_comes_with_the_feed_backs_record_holding_is_booked_once_and_M1bs_premises_1_3_and_5_are_tried
title: In the world of marks in word form: from a settled state the ring's own steps turn nothing, so each quarter turn of the modulator comes with the feed-back and its record; the protocol of the place and then any number of knocks bill what the protocol alone bills; four knocks run back to the same physical state; and the sides before and after a knock stay equal after words that keep no record and are brought apart by one word that keeps a record
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 14:44 Pacific time: "consider this and proeed", with Sib's account of
 its matched reading of 14:42 pasted above it. A direction. No ruling. Target T1 of THE ONE PLAN.
 Sib's message 016 of 14:42, item 4: "Please type "from a settled state four steps of the ring alone change
 no output", or show me wrong." Sib is right, and PART 1 types it. Item 5 and section 5 of Sib's matched
 reading say what edge M1b's premises 1, 3 and 5 would be in this world; PARTS 2 to 4 try them.
 Edge M1b's premises, from the seeker seat's CHAIN_MAP.json as read today: 1, "Recover the actual eta/A/R
 action square or equivalent typed path/reference identities; context labels are not full Held objects.";
 3, "The prior exact TwoSided pair has equal stored outputs after every common successful suffix. Its
 domain difference is not silently a successful-record difference."; 5, "An internal edge of the same
 original full Run is eligible; extension after full p is optional. The tested-task needed-record locator
 does not supply physical use, movement or local standalone admission."
 CONSULTED FIRST. Sib's message 016, its matched reading of 14:42 and its node S file of 14:42, in full.
 This seat's passes 204, 207, 209 and 211 (the statements used). NOT CONSULTED: the seeker seat's Lean for
 edge M1b and its two-sided pair; the papers; the codebank.
status: every theorem is said of SUPPLIED data: the world in word form (pass 211), the modulator's context
 (pass 204), the signs and the carrier (pass 207), and two test wires of this pass. IT CORRECTS THIS SEAT'S
 WORDING OF PASS 211: "the quarter turn of the two outputs is free" does not follow from
 four_steps_of_the_ring_keep_no_record and is not so of the modulator's own motion. THIS IS NOT EDGE M1b:
 its premises speak of the seeker seat's action square, two-sided pair and original run, and none of those
 objects is in this tree. PART 4 shows that this world's pair is NOT of the kind premise 3 describes: one
 more word makes its difference a difference of record. In this world the clause on use is met by fiat.
 Nothing is derived from the declared inputs.
statement: PART 1. A settled ring stays as it is under its own steps; from a settled state steps of the
 ring alone change no reading, leave what can follow, and change no output; each quarter turn comes with
 the feed-back and its record. PART 2. The protocol of the place keeps its record; the protocol and then
 any number of knocks keep exactly that record, bill what the protocol alone bills, can follow every
 state, and leave the side marked. PART 3. With the ring settled the empty word and four knocks can both
 follow and end in the same physical state, and fewer knocks do not. PART 4. With the side's record kept,
 after every word that keeps no record the sides before and after a knock are equal; a knock turns the
 cell inside the mark over; one wire makes the side read that cell, keeps the record of the place, can
 follow both states and leaves their sides unequal; and, of every context, two states that differ in what
 can follow are brought by one common word to a difference at some place's own cell. PART 5. A wire that turns the two outputs with no
 feed-back keeps no record and is the carrier's quarter turn from every state, and from a settled state
 it leaves the ring unsettled.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that edge M1b holds or fails.
-/
import Definitions.Def_APFMark_TwoWiresOfTheModulatorsContextOneDrawsTheCellAtTheOwnCellAndOneTurnsTheTwoOutputs
import Theorems.Thm_APFMark_the_world_of_marks_in_word_form_meets_the_proposed_form_of_the_reduced_B06_with_the_bill_said_of_processes_the_alignment_shown_being_the_modulators_one_place

set_option autoImplicit false
namespace APFMark.Words

open LawsOfForm APFPaper1.Continuation
open APFMark.Inside (Wire runWire sideAt canChangeSide modulator marksAt feedBack ringWireIn knockIn
  cellIn readsCell outputsAsCoords)

/-! ## Part 1. A settled ring's own steps turn nothing -/

/-- A settled ring stays as it is under its own steps. -/
theorem a_settled_ring_stays_as_it_is_under_its_own_steps (b : Bool) (r : Fin 8 → Bool)
    (h : eightStep b r = r) (n : Nat) : settle eightStep b n r = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show eightStep b (settle eightStep b n r) = r
    rw [ih, h]

/-- From a settled state, steps of the ring alone change nothing that the cell and the ring read. -/
theorem from_a_settled_state_steps_of_the_ring_alone_change_no_reading (n : Nat)
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    readsCell ((runWire modulator.dims (ringWireIn cellIn))^[n] z) = readsCell z := by
  have s2 := (APFMark.Inside.steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark
    cellIn n z).2
  have s3 := APFMark.Inside.steps_of_the_ring_wire_read_as_the_archives_settling cellIn
    (value (z.2 0)) z (fun y _ h2 => congrArg value h2) n
  have hz' : eightStep (value (z.2 0)) (fun k : Fin 8 => value (z.2 k.succ)) =
      fun k : Fin 8 => value (z.2 k.succ) := hz
  rw [a_settled_ring_stays_as_it_is_under_its_own_steps _ _ hz' n] at s3
  exact Prod.ext (congrArg value s2) s3

/-- From a settled state, steps of the ring alone leave what can follow as it is: the physical state
does not change. -/
theorem from_a_settled_state_steps_of_the_ring_alone_leave_what_can_follow (n : Nat)
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    InClass modulator ((runWire modulator.dims (ringWireIn cellIn))^[n] z) =
      InClass modulator z := by
  have e := from_a_settled_state_steps_of_the_ring_alone_change_no_reading n z hz
  have s := APFMark.Inside.steps_of_the_ring_wire_leave_the_places_cell_and_the_cell_inside_its_mark
    cellIn n z
  refine (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell modulator
    _ z).mpr ⟨fun i => ?_, fun j => ?_⟩
  · have hi : i = 0 := Fin.eq_zero i
    rw [hi, s.1]
  · refine Fin.cases ?_ (fun k => ?_) j
    · rw [s.2]
    · exact congrFun (congrArg Prod.snd e) k

/-- From a settled state, four steps of the ring alone change no output. -/
theorem from_a_settled_state_four_steps_of_the_ring_alone_change_no_output (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    outputsAsCoords ((runWire modulator.dims (ringWireIn cellIn))^[4] z) = outputsAsCoords z := by
  unfold outputsAsCoords
  rw [from_a_settled_state_steps_of_the_ring_alone_change_no_reading 4 z hz]

/-- So each quarter turn of a settled modulator comes with the feed-back and its record: the ring's
four steps alone leave the two outputs; the knock turns them a quarter; and the knock keeps the record
of its place. What keeps no record is the ring settling, not the turn. -/
theorem each_quarter_turn_of_a_settled_modulator_comes_with_the_feed_back_and_its_record
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    outputsAsCoords ((runWire modulator.dims (ringWireIn cellIn))^[4] z) = outputsAsCoords z ∧
      outputsAsCoords (knockIn cellIn z) = APFPaper5.K3.coordQuarter (outputsAsCoords z) ∧
      keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator (knockRun cellIn) =
        {0} :=
  ⟨from_a_settled_state_four_steps_of_the_ring_alone_change_no_output z hz,
    APFMark.Inside.with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs z
      hz,
    a_knock_keeps_exactly_the_record_of_its_place cellIn⟩

/-! ## Part 2. Holding is booked once -/

/-- The wire of the protocol of the modulator's place keeps the record of the place. -/
theorem the_protocol_of_the_place_keeps_its_record :
    (0 : Fin (modulator.dims.1 + 1)) ∈ keptFrag modulator modulator modulator
      (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ))) := by
  have h := the_protocol_of_the_modulators_place_maintains_its_record 0
  have h' : (0 : Fin (modulator.dims.1 + 1)) ∈ keptFrag modulator modulator modulator
      (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ))) ∪
        ∅ := h
  rw [Finset.union_empty] at h'
  exact h'

/-- The protocol of the place and then any number of knocks keep exactly the record of the place. -/
theorem the_protocol_and_then_any_number_of_knocks_keep_exactly_the_record_of_the_place (a : Expr)
    (n : Nat) :
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator
      (Word.cons
        (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ)))
        (knocksRun a n)) = {0} := by
  ext i
  have hi : i = 0 := Fin.eq_zero i
  rw [hi]
  constructor
  · intro _
    exact Finset.mem_singleton_self _
  · intro _
    show (0 : Fin (modulator.dims.1 + 1)) ∈ keptFrag modulator modulator modulator
      (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ))) ∪
        keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator (knocksRun a n)
    exact Finset.mem_union_left _ the_protocol_of_the_place_keeps_its_record

/-- So the protocol and then any number of knocks bill what the protocol alone bills: the knocks add
nothing to the bill of holding. -/
theorem the_protocol_and_then_any_number_of_knocks_bill_what_the_protocol_alone_bills (a : Expr)
    (n : Nat) :
    calibration modulator (resource modulator ⟨modulator, Word.cons
        (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ)))
        (knocksRun a n)⟩) =
      calibration modulator
        (resource modulator (pOf modulator (marksAt modulator Finset.univ)).val) := by
  have h1 : resource modulator ⟨modulator, Word.cons
      (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ)))
      (knocksRun a n)⟩ = {0} :=
    the_protocol_and_then_any_number_of_knocks_keep_exactly_the_record_of_the_place a n
  have h2 : resource modulator (pOf modulator (marksAt modulator Finset.univ)).val = {0} :=
    the_protocol_and_then_any_number_of_knocks_keep_exactly_the_record_of_the_place a 0
  rw [h1, h2]

/-- The protocol and then any number of knocks can follow every state. -/
theorem the_protocol_and_then_any_number_of_knocks_can_follow_every_state (a : Expr) (n : Nat)
    (z : St modulator) :
    InClass modulator z ⟨modulator, Word.cons
      (Fr.wire modulator (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ)))
      (knocksRun a n)⟩ :=
  (a_word_can_follow_exactly_when_it_runs modulator z _).mpr
    ⟨_, _, ⟨trivial, rfl⟩, any_number_of_knocks_run_from_every_state a n _⟩

/-- Under the protocol of the place the side stays marked through any number of knocks. -/
theorem under_the_protocol_of_the_place_the_side_stays_marked_through_any_number_of_knocks
    (n : Nat) (z : St modulator) :
    sideAt modulator.dims modulator.content 0
      ((knockIn cellIn)^[n] (runWire modulator.dims
        (APFMark.Inside.prWire modulator.dims (marksAt modulator Finset.univ)) z)) = true := by
  have e := APFMark.Inside.every_protocol_is_a_wire modulator (marksAt modulator Finset.univ) z
  have h := (APFMark.Inside.with_the_sides_record_kept_the_side_stays_marked_and_the_ring_turns_on
    (APFMark.Inside.pOf modulator (marksAt modulator Finset.univ))
    (by
      rw [APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places]
      exact Finset.mem_univ _) z n).1
  rw [← e] at h
  exact h

/-! ## Part 3. The pair of paths and the return -/

/-- With the ring settled: the empty word and the word of four knocks can both follow; the four knocks
run to a state with the same profile; and one, two or three knocks do not. -/
theorem with_the_ring_settled_four_knocks_run_back_to_the_same_physical_state_and_fewer_do_not
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    InClass modulator z ⟨modulator, knocksRun cellIn 0⟩ ∧
      InClass modulator z ⟨modulator, knocksRun cellIn 4⟩ ∧
      Executes step (knocksRun cellIn 4) z ((knockIn cellIn)^[4] z) ∧
      InClass modulator ((knockIn cellIn)^[4] z) = InClass modulator z ∧
      ∀ n, 0 < n → n < 4 → InClass modulator ((knockIn cellIn)^[n] z) ≠ InClass modulator z := by
  have h :=
    APFMark.Inside.with_the_ring_settled_the_physical_state_is_back_after_four_knocks_and_not_before
      z hz
  have key : ∀ x y : St modulator, InClass modulator x = InClass modulator y ↔
      APFMark.Inside.follows modulator x = APFMark.Inside.follows modulator y := fun x y =>
    (the_physical_states_are_those_of_the_world_with_wires_as_its_processes modulator x y).trans
      (APFMark.Wired.two_states_have_the_same_profile_exactly_when_they_had_it_before modulator x
        y)
  exact ⟨any_number_of_knocks_can_follow_every_state cellIn 0 z,
    any_number_of_knocks_can_follow_every_state cellIn 4 z,
    any_number_of_knocks_run_from_every_state cellIn 4 z, (key _ _).mpr h.1,
    fun n h0 h4 e => h.2 n h0 h4 ((key _ _).mp e)⟩

/-! ## Part 4. Equal sides after common words -/

/-- With the side's record kept, after every word that keeps no record the sides of a state and of the
state after a knock are equal. -/
theorem with_the_sides_record_kept_no_word_that_keeps_no_record_brings_the_sides_apart
    (z : St modulator) (hk : value (z.1 0) = true) (W : Word Fr modulator modulator)
    (y y' : St modulator)
    (hW : keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator W = ∅)
    (h1 : Executes step W z y) (h2 : Executes step W (knockIn cellIn z) y') :
    sideAt modulator.dims modulator.content 0 y = sideAt modulator.dims modulator.content 0 y' := by
  have a := a_closed_word_that_keeps_no_record_changes_no_distinction modulator W z y hW h1
    (sideAt modulator.dims modulator.content 0) ⟨0, rfl⟩
  have b := a_closed_word_that_keeps_no_record_changes_no_distinction modulator W
    (knockIn cellIn z) y' hW h2 (sideAt modulator.dims modulator.content 0) ⟨0, rfl⟩
  have c : sideAt modulator.dims modulator.content 0 (knockIn cellIn z) =
      sideAt modulator.dims modulator.content 0 z :=
    (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn z hk 1).trans
      (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn z hk
        0).symm
  rw [a, b, c]

/-- A knock turns the cell inside the mark over. -/
theorem a_knock_turns_the_cell_inside_the_mark_over (z : St modulator) :
    value ((knockIn cellIn z).2 0) = !(value (z.2 0)) :=
  congrArg Prod.fst (APFMark.Inside.a_knock_given_the_cell_reads_as_the_archives_knock z)

/-- After the wire that draws the cell at the own cell, the side reads what the cell read. -/
theorem the_cell_drawn_at_the_own_cell_makes_the_side_read_the_cell (z : St modulator) :
    sideAt modulator.dims modulator.content 0 (runWire modulator.dims cellToOwnCell z) =
      value (z.2 0) := by
  rw [APFMark.Inside.the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
    APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside]
  have e1 : (runWire modulator.dims cellToOwnCell z).1 0 = z.2 0 := rfl
  have e2 : value ((runWire modulator.dims cellToOwnCell z).2 0) = true := rfl
  rw [e1, e2]
  simp

/-- That wire keeps the record of the place: it can change the side. -/
theorem the_wire_that_draws_the_cell_at_the_own_cell_keeps_the_record_of_the_place :
    (0 : Fin (modulator.dims.1 + 1)) ∈
      keptFrag modulator modulator modulator (Fr.wire modulator cellToOwnCell) := by
  refine (what_a_wire_keeps modulator cellToOwnCell 0).mpr
    ⟨((fun _ => Form.blank, fun _ => Form.blank) : St modulator), ?_⟩
  rw [the_cell_drawn_at_the_own_cell_makes_the_side_read_the_cell,
    APFMark.Inside.the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside]
  decide

/-- One word that keeps a record brings the sides before and after a knock apart: the wire that draws
the cell at the own cell can follow both states, and after it their sides are unequal. So in this world
the difference a knock makes off the list is not kept from the records by every common word. -/
theorem one_word_that_keeps_a_record_brings_the_sides_before_and_after_a_knock_apart
    (z : St modulator) :
    InClass modulator z (one modulator (Fr.wire modulator cellToOwnCell)) ∧
      InClass modulator (knockIn cellIn z) (one modulator (Fr.wire modulator cellToOwnCell)) ∧
      sideAt modulator.dims modulator.content 0 (runWire modulator.dims cellToOwnCell z) ≠
        sideAt modulator.dims modulator.content 0
          (runWire modulator.dims cellToOwnCell (knockIn cellIn z)) := by
  refine ⟨every_wire_can_follow_every_state _ _ _, every_wire_can_follow_every_state _ _ _, ?_⟩
  rw [the_cell_drawn_at_the_own_cell_makes_the_side_read_the_cell,
    the_cell_drawn_at_the_own_cell_makes_the_side_read_the_cell,
    a_knock_turns_the_cell_inside_the_mark_over]
  cases value (z.2 0) <;> decide

/-- Said of every context and every two states: if they differ in what can follow, one common word
brings them to states that differ in value at some place's own cell. The word is empty, or it is the one
wire that brings a cell off the list in. So in this world no difference of what can follow is kept from
the stored cells by every common word. -/
theorem two_states_that_differ_in_what_can_follow_are_brought_by_one_common_word_to_a_difference_at_an_own_cell
    (g : Ctx) (x y : St g) (h : InClass g x ≠ InClass g y) :
    ∃ (W : Word Fr g g) (x' y' : St g) (i : Fin (g.dims.1 + 1)),
      Executes step W x x' ∧ Executes step W y y' ∧ value (x'.1 i) ≠ value (y'.1 i) := by
  by_cases h1 : ∀ i, value (x.1 i) = value (y.1 i)
  · have h2 : ¬ ∀ j, value (x.2 j) = value (y.2 j) := fun h2 =>
      h ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g x
        y).mpr ⟨h1, h2⟩)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    refine ⟨Word.single (Fr.wire g (bringIn g j)), runWire g.dims (bringIn g j) x,
      runWire g.dims (bringIn g j) y, 0, ⟨_, ⟨trivial, rfl⟩, rfl⟩, ⟨_, ⟨trivial, rfl⟩, rfl⟩, ?_⟩
    have ex : (runWire g.dims (bringIn g j) x).1 0 = x.2 j :=
      APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell g.dims x j
    have ey : (runWire g.dims (bringIn g j) y).1 0 = y.2 j :=
      APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell g.dims y j
    rw [ex, ey]
    exact hj
  · obtain ⟨i, hi⟩ := not_forall.mp h1
    exact ⟨Word.nil g, x, y, i, rfl, rfl, hi⟩

/-! ## Part 5. A turn of the outputs with no feed-back -/

/-- The wire that turns the two outputs keeps no record: it changes no side. -/
theorem the_wire_that_turns_the_two_outputs_keeps_no_record :
    keptFrag modulator modulator modulator (Fr.wire modulator turnOutputsWire) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨z, hz⟩ := (what_a_wire_keeps modulator turnOutputsWire i).mp hi
  apply hz
  have hi0 : i = 0 := Fin.eq_zero i
  rw [hi0]
  have e1 : (runWire modulator.dims turnOutputsWire z).1 0 = z.1 0 := rfl
  have e2 : (runWire modulator.dims turnOutputsWire z).2 0 = z.2 0 := rfl
  rw [APFMark.Inside.the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside,
    APFMark.Inside.the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside, e1, e2]

/-- From every state the wire that turns the two outputs is the carrier's quarter turn of the outputs
read as signs. -/
theorem the_wire_that_turns_the_two_outputs_is_the_carriers_quarter_turn_from_every_state
    (z : St modulator) :
    outputsAsCoords (runWire modulator.dims turnOutputsWire z) =
      APFPaper5.K3.coordQuarter (outputsAsCoords z) := by
  have e3 : (readsCell (runWire modulator.dims turnOutputsWire z)).2 3 = !((readsCell z).2 7) :=
    rfl
  have e7 : (readsCell (runWire modulator.dims turnOutputsWire z)).2 7 = (readsCell z).2 3 := rfl
  unfold outputsAsCoords APFPaper5.K3.coordQuarter
  rw [e3, e7, APFMark.Inside.the_sign_of_a_value_turned_over_is_the_sign_reversed]
  simp

/-- From a settled state the wire that turns the two outputs leaves the ring unsettled: each output is
fixed by cells the wire does not touch. So this turn, which keeps no record, is not the modulator's
own motion. -/
theorem from_a_settled_state_the_wire_that_turns_the_two_outputs_leaves_the_ring_unsettled
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    ¬ APFPaper5.K1.SideAndRing.held (readsCell (runWire modulator.dims turnOutputsWire z)) := by
  intro h
  have a3 : nor2 ((readsCell z).2 2) ((readsCell z).2 4) = (readsCell z).2 3 := congrFun hz 3
  have a7 : nor2 ((readsCell z).2 6) ((readsCell z).2 5) = (readsCell z).2 7 := congrFun hz 7
  have b3 : nor2 ((readsCell z).2 2) ((readsCell z).2 4) = !((readsCell z).2 7) := congrFun h 3
  have b7 : nor2 ((readsCell z).2 6) ((readsCell z).2 5) = (readsCell z).2 3 := congrFun h 7
  rw [a3] at b3
  rw [a7] at b7
  revert b3 b7
  generalize (readsCell z).2 3 = p
  generalize (readsCell z).2 7 = q
  cases p <;> cases q <;> simp

end APFMark.Words
