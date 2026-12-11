/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side
title: The world of marks put in the foundation's word data: every word bills no more than the capacity, so a word can follow exactly when it runs; the physical states are the same as before; a knock of the modulator, as a run of five steps, can follow every state, any number of times running, and bills one record; and a word that keeps no record changes no side
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 14:22 Pacific time: "proceed - check sib note first". A direction.
 No ruling. Targets T1 and T5 of THE ONE PLAN. It answers the failure of this seat's pass 210 (under the
 wired world's chosen rule a knock can follow no state) and Sib's message 013 of 14:08, item 7.
 CONSULTED FIRST. As in the definition file of this pass; and this seat's passes 204, 208, 209 and 210 (the
 statements used); Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes, in full, for the sentences
 this file is set beside; the ruling record of 2026-11-26 on the three ways of booking, in full.
 NOT CONSULTED: the seeker seat's Lean for node S and edge M1b; the papers; the codebank.
status: every theorem is said of SUPPLIED data, the world of Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings.
 What can follow is NOT chosen here: it is the foundation's `Cont`. What IS chosen: the fragments, and what
 a wire keeps (the sides it can change; pass 200's typing, not ruled). THE DECLARED FORMS HAVE NOT BEEN RUN
 OVER THIS WORLD, and it is NOT shown to meet the proposed form of B06 with the bill said of processes:
 PART 5 gives that form's sentence on the bill and its last sentence only, the last at the level of raw
 states. In this world the capacity never binds: a context has as many units as places. Nothing is
 derived from the declared inputs.
statement: PART 1. What a wire keeps; a reading keeps none; every word bills one unit a record and no more
 than the capacity; so a word can follow exactly when it runs. PART 2. A word runs alike from states that
 agree in value; a wire then a reading can follow exactly where the wire leaves that cell marked; two
 states have the same profile exactly when they agree in value at every cell; the physical states are
 those of the world with wires as its processes. PART 3. Every wire can follow every state; a knock runs
 from every state, and so does any number of knocks; they can follow every state; after any number a knock
 can follow again; with the ring settled a knock changes what can follow. PART 4. A step of the ring keeps
 no record; the feed-back keeps the record of its place; a knock keeps exactly that record and bills one
 unit; any number of knocks in one word bill no more than one unit; four steps of the ring keep no record.
 PART 5. A word that keeps no record changes no side, and no distinction; what a wire keeps is the least
 keeping under which a wire changes no side whose record it does not keep; and given nothing the feed-back
 leaves no mark at the place's own cell and can change its side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that edge M1b holds.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Theorems.Thm_APFMark_wires_compose_so_a_knock_is_one_process_of_the_context_it_changes_what_can_follow_changes_no_side_under_a_kept_record_and_is_the_carriers_quarter_turn
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark.Words

open LawsOfForm APFPaper1.Continuation
open APFMark.Inside (Wire runWire drawCell cellReads sideAt canChangeSide modulator feedBack
  ringWireIn knockIn cellIn readsCell)

/-! ## Part 1. Bills -/

/-- What a wire keeps: the record of each place whose side it can change. -/
theorem what_a_wire_keeps (g : Ctx) (w : Wire g.dims) (i : Fin (g.dims.1 + 1)) :
    i ∈ keptFrag g g g (Fr.wire g w) ↔ i ∈ canChangeSide g (runWire g.dims w) := by
  classical
  constructor
  · intro h
    obtain ⟨_, _, hi⟩ := (Finset.mem_filter.mp h).2
    exact hi
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, i.isLt, h⟩

/-- A reading keeps no record. -/
theorem a_reading_keeps_no_record (g : Ctx) (i : Fin (g.dims.1 + 1)) :
    keptFrag g g g (Fr.read g i) = ∅ := rfl

/-- Every word, protocol or not, bills one unit for each record its fragments keep, and nothing
else. -/
theorem every_word_bills_one_unit_a_record (g : Ctx) (w : WordFrom Fr g) :
    ((calibration g (resource g w) : NNReal) : ℝ) =
      1 * ((keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g w.2).card : ℝ) := by
  show ((((keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g w.2).card : ℕ) :
    NNReal) : ℝ) = 1 * (((keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g
      w.2).card : ℕ) : ℝ)
  simp

/-- Every word bills no more than the capacity: a context has as many units as places. -/
theorem every_word_bills_no_more_than_the_capacity (g : Ctx) (w : WordFrom Fr g) :
    calibration g (resource g w) ≤ cap g := by
  show (((resource g w).card : ℕ) : NNReal) ≤ ((g.dims.1 + 1 : ℕ) : NNReal)
  exact Nat.cast_le.mpr (APFMark.Wired.a_set_of_places_is_no_larger_than_the_context g _)

/-- So a word can follow a state exactly when it runs from it. -/
theorem a_word_can_follow_exactly_when_it_runs (g : Ctx) (x : St g) (w : WordFrom Fr g) :
    InClass g x w ↔ ∃ y : St w.1, Executes step w.2 x y :=
  ⟨fun h => h.1, fun h => ⟨h, every_word_bills_no_more_than_the_capacity g w⟩⟩

/-! ## Part 2. The physical states -/

/-- A wire takes states that agree in value at every cell to states that agree in value at every
cell. -/
theorem a_wire_takes_states_that_agree_in_value_to_states_that_agree (g : Ctx) (w : Wire g.dims)
    (x y : St g) (h1 : ∀ i, value (x.1 i) = value (y.1 i))
    (h2 : ∀ j, value (x.2 j) = value (y.2 j)) :
    (∀ i, value ((runWire g.dims w x).1 i) = value ((runWire g.dims w y).1 i)) ∧
      ∀ j, value ((runWire g.dims w x).2 j) = value ((runWire g.dims w y).2 j) := by
  have hr : cellReads g.dims x = cellReads g.dims y :=
    APFMark.Inside.states_that_agree_in_value_at_every_cell_read_alike g.dims x y h1 h2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · show value (drawCell g.dims x (w.1 i)) = value (drawCell g.dims y (w.1 i))
    rw [APFMark.Inside.what_is_drawn_on_a_state_reads_as_the_archives_evaluation,
      APFMark.Inside.what_is_drawn_on_a_state_reads_as_the_archives_evaluation, hr]
  · show value (drawCell g.dims x (w.2 j)) = value (drawCell g.dims y (w.2 j))
    rw [APFMark.Inside.what_is_drawn_on_a_state_reads_as_the_archives_evaluation,
      APFMark.Inside.what_is_drawn_on_a_state_reads_as_the_archives_evaluation, hr]

/-- A word runs alike from states that agree in value at every cell: where it runs from one it runs
from the other, to states that again agree. -/
theorem a_word_runs_alike_from_states_that_agree_in_value {g h : Ctx} (W : Word Fr g h) :
    ∀ (x y : St g) (x' : St h), (∀ i, value (x.1 i) = value (y.1 i)) →
      (∀ j, value (x.2 j) = value (y.2 j)) → Executes step W x x' →
      ∃ y' : St h, Executes step W y y' ∧ (∀ i, value (x'.1 i) = value (y'.1 i)) ∧
        ∀ j, value (x'.2 j) = value (y'.2 j) := by
  induction W with
  | nil g =>
    intro x y x' h1 h2 he
    have e : x = x' := he
    subst e
    exact ⟨y, rfl, h1, h2⟩
  | cons f w ih =>
    intro x y x' h1 h2 he
    obtain ⟨z, ⟨hr, hz⟩, hw⟩ := he
    cases f with
    | wire w0 =>
      have ha := a_wire_takes_states_that_agree_in_value_to_states_that_agree _ w0 x y h1 h2
      have hz' : z = runWire _ w0 x := hz
      subst hz'
      obtain ⟨y', hy', hv⟩ := ih (runWire _ w0 x) (runWire _ w0 y) x' ha.1 ha.2 hw
      exact ⟨y', ⟨runWire _ w0 y, ⟨trivial, rfl⟩, hy'⟩, hv⟩
    | read i =>
      have hz' : z = x := hz
      subst hz'
      have hr' : value (z.1 i) = true := hr
      obtain ⟨y', hy', hv⟩ := ih z y x' h1 h2 hw
      exact ⟨y', ⟨y, ⟨(h1 i).symm.trans hr', rfl⟩, hy'⟩, hv⟩

/-- A wire and then a reading of a place's own cell can follow a state exactly where the wire leaves
that cell marked. -/
theorem a_wire_then_a_reading_can_follow_exactly_where_the_wire_leaves_that_cell_marked (g : Ctx)
    (w : Wire g.dims) (i : Fin (g.dims.1 + 1)) (x : St g) :
    InClass g x ⟨g, Word.cons (Fr.wire g w) (Word.single (Fr.read g i))⟩ ↔
      value ((runWire g.dims w x).1 i) = true := by
  rw [a_word_can_follow_exactly_when_it_runs]
  constructor
  · rintro ⟨y, z1, ⟨_, hz1⟩, z2, ⟨hr, _⟩, _⟩
    have hz1' : z1 = runWire g.dims w x := hz1
    have hr' : value (z1.1 i) = true := hr
    rw [hz1'] at hr'
    exact hr'
  · intro h
    exact ⟨runWire g.dims w x, runWire g.dims w x, ⟨trivial, rfl⟩, runWire g.dims w x, ⟨h, rfl⟩,
      rfl⟩

/-- The reading of a place's own cell can follow a state exactly where that cell is marked. -/
theorem the_reading_of_a_places_own_cell_can_follow_exactly_where_it_is_marked (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (x : St g) :
    InClass g x (one g (Fr.read g i)) ↔ value (x.1 i) = true := by
  rw [a_word_can_follow_exactly_when_it_runs]
  constructor
  · rintro ⟨y, z1, ⟨hr, _⟩, _⟩
    exact hr
  · intro h
    exact ⟨x, x, ⟨h, rfl⟩, rfl⟩

/-- The word that reads a cell off the list can follow a state exactly where that cell is marked. -/
theorem the_word_that_reads_a_cell_off_the_list_can_follow_exactly_where_it_is_marked (g : Ctx)
    (j : Fin (g.dims.2 + 1)) (x : St g) : InClass g x (readOff g j) ↔ value (x.2 j) = true := by
  have e : (runWire g.dims (bringIn g j) x).1 0 = x.2 j :=
    APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell g.dims x j
  have h := a_wire_then_a_reading_can_follow_exactly_where_the_wire_leaves_that_cell_marked g
    (bringIn g j) 0 x
  rw [e] at h
  exact h

/-- Two states have the same profile exactly when they agree in value at every cell. -/
theorem two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell (g : Ctx)
    (x y : St g) :
    InClass g x = InClass g y ↔
      (∀ i, value (x.1 i) = value (y.1 i)) ∧ ∀ j, value (x.2 j) = value (y.2 j) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hx := the_reading_of_a_places_own_cell_can_follow_exactly_where_it_is_marked g i x
      have hy := the_reading_of_a_places_own_cell_can_follow_exactly_where_it_is_marked g i y
      rw [h] at hx
      exact Bool.eq_iff_iff.mpr (hx.symm.trans hy)
    · have hx := the_word_that_reads_a_cell_off_the_list_can_follow_exactly_where_it_is_marked g j x
      have hy := the_word_that_reads_a_cell_off_the_list_can_follow_exactly_where_it_is_marked g j y
      rw [h] at hx
      exact Bool.eq_iff_iff.mpr (hx.symm.trans hy)
  · rintro ⟨h1, h2⟩
    funext w
    apply propext
    rw [a_word_can_follow_exactly_when_it_runs, a_word_can_follow_exactly_when_it_runs]
    constructor
    · rintro ⟨x', hx'⟩
      obtain ⟨y', hy', _⟩ := a_word_runs_alike_from_states_that_agree_in_value w.2 x y x' h1 h2 hx'
      exact ⟨y', hy'⟩
    · rintro ⟨y', hy'⟩
      obtain ⟨x', hx', _⟩ := a_word_runs_alike_from_states_that_agree_in_value w.2 y x y'
        (fun i => (h1 i).symm) (fun j => (h2 j).symm) hy'
      exact ⟨x', hx'⟩

/-- The physical states are those of the world with wires as its processes: two states have the same
profile here exactly when they had it there. -/
theorem the_physical_states_are_those_of_the_world_with_wires_as_its_processes (g : Ctx)
    (x y : St g) :
    InClass g x = InClass g y ↔ APFMark.Wired.follows g x = APFMark.Wired.follows g y :=
  (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g x y).trans
    (APFMark.Wired.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell
      g x y).symm

/-- Each distinction is fixed by what can follow. -/
theorem each_distinction_is_fixed_by_what_can_follow (g : Ctx)
    (d : {d : St g → Bool // APFMark.Inside.Delta g d}) (x y : St g)
    (h : InClass g x = InClass g y) : d.val x = d.val y := by
  obtain ⟨h1, h2⟩ :=
    (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g x y).mp h
  obtain ⟨i, hi⟩ := d.property
  rw [hi]
  exact APFMark.Inside.states_that_agree_in_value_at_every_cell_have_every_side_alike g.dims
    g.content x y h1 h2 i

/-! ## Part 3. The knock can follow -/

/-- Every wire, as a word of one fragment, can follow every state. -/
theorem every_wire_can_follow_every_state (g : Ctx) (w : Wire g.dims) (x : St g) :
    InClass g x (one g (Fr.wire g w)) :=
  (a_word_can_follow_exactly_when_it_runs g x _).mpr
    ⟨runWire g.dims w x, runWire g.dims w x, ⟨trivial, rfl⟩, rfl⟩

/-- A knock, as a run of five steps, runs from every state to the state the knock makes. -/
theorem a_knock_runs_from_every_state (a : Expr) (z : St modulator) :
    Executes step (knockRun a) z (knockIn a z) :=
  ⟨_, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩,
    rfl⟩

/-- Any number of knocks, one run after another, run from every state. -/
theorem any_number_of_knocks_run_from_every_state (a : Expr) (n : Nat) :
    ∀ z : St modulator, Executes step (knocksRun a n) z ((knockIn a)^[n] z) := by
  induction n with
  | zero =>
    intro z
    exact rfl
  | succ n ih =>
    intro z
    exact (executes_append step (knockRun a) (knocksRun a n) z _).mpr
      ⟨knockIn a z, a_knock_runs_from_every_state a z, ih (knockIn a z)⟩

/-- So any number of knocks can follow every state. -/
theorem any_number_of_knocks_can_follow_every_state (a : Expr) (n : Nat) (z : St modulator) :
    InClass modulator z ⟨modulator, knocksRun a n⟩ :=
  (a_word_can_follow_exactly_when_it_runs modulator z _).mpr
    ⟨_, any_number_of_knocks_run_from_every_state a n z⟩

/-- After any number of knocks a knock can follow again: the wave is a run of steps each of which can
follow where it stands. -/
theorem after_any_number_of_knocks_a_knock_can_follow_again (a : Expr) (n : Nat)
    (z : St modulator) : InClass modulator ((knockIn a)^[n] z) ⟨modulator, knockRun a⟩ :=
  (a_word_can_follow_exactly_when_it_runs modulator _ _).mpr
    ⟨_, a_knock_runs_from_every_state a _⟩

/-- With the ring settled, a knock changes what can follow. -/
theorem with_the_ring_settled_a_knock_changes_what_can_follow (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    InClass modulator z ≠ InClass modulator (knockIn cellIn z) := fun h =>
  APFMark.Wired.with_the_ring_settled_a_knock_changes_what_can_follow z hz
    ((the_physical_states_are_those_of_the_world_with_wires_as_its_processes modulator z
      (knockIn cellIn z)).mp h)

/-! ## Part 4. What the knock keeps -/

/-- A step of the ring keeps no record: it changes no side. -/
theorem a_step_of_the_ring_keeps_no_record (a : Expr) :
    keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨z, hz⟩ := (what_a_wire_keeps modulator (ringWireIn a) i).mp hi
  apply hz
  have hi0 : i = 0 := Fin.eq_zero i
  rw [hi0]
  have hs := APFMark.Inside.one_step_of_the_ring_wire_leaves_the_places_cell_and_the_cell_inside_its_mark
    a z
  rw [APFMark.Inside.the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside,
    APFMark.Inside.the_side_of_a_place_with_a_mark_that_has_one_cell_inside modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside, hs.1, hs.2]

/-- The feed-back keeps the record of its place: it can change that side. -/
theorem the_feed_back_keeps_the_record_of_its_place :
    keptFrag modulator modulator modulator (Fr.wire modulator (feedBack modulator 0 0)) = {0} := by
  ext i
  have hi0 : i = 0 := Fin.eq_zero i
  rw [hi0]
  constructor
  · intro _
    exact Finset.mem_singleton_self _
  · intro _
    exact (what_a_wire_keeps modulator (feedBack modulator 0 0) 0).mpr
      (APFMark.Inside.the_feed_back_can_change_the_side_of_the_place modulator 0 0
        APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside)

/-- A knock keeps exactly the record of its place. -/
theorem a_knock_keeps_exactly_the_record_of_its_place (a : Expr) :
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator (knockRun a) = {0} := by
  show keptFrag modulator modulator modulator (Fr.wire modulator (feedBack modulator 0 0)) ∪
    (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪
      (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪
        (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪
          (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪ ∅)))) = {0}
  rw [the_feed_back_keeps_the_record_of_its_place, a_step_of_the_ring_keeps_no_record]
  simp

/-- So a knock bills one unit. -/
theorem a_knock_bills_one_unit (a : Expr) :
    ((calibration modulator (resource modulator ⟨modulator, knockRun a⟩) : NNReal) : ℝ) = 1 := by
  rw [every_word_bills_one_unit_a_record]
  show 1 * ((keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator
    (knockRun a)).card : ℝ) = 1
  rw [a_knock_keeps_exactly_the_record_of_its_place]
  simp

/-- Any number of knocks, taken as one word, bill no more than one unit: the form counts each record
once, however many of the word's fragments keep it. -/
theorem any_number_of_knocks_in_one_word_bill_no_more_than_one_unit (a : Expr) (n : Nat) :
    calibration modulator (resource modulator ⟨modulator, knocksRun a n⟩) ≤ 1 := by
  have h := every_word_bills_no_more_than_the_capacity modulator ⟨modulator, knocksRun a n⟩
  have hc : cap modulator = 1 := by
    show ((0 + 1 : ℕ) : NNReal) = 1
    simp
  rw [hc] at h
  exact h

/-- The four steps of the ring alone keep no record. CORRECTED at pass 212, on Sib's reading of 14:42:
this does not say the quarter turn of the two outputs is free. From a settled state the ring's own
steps turn nothing; the outputs turn only with the feed-back, which keeps the record of its place. -/
theorem four_steps_of_the_ring_keep_no_record (a : Expr) :
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag modulator
      (Word.cons (Fr.wire modulator (ringWireIn a))
        (Word.cons (Fr.wire modulator (ringWireIn a))
          (Word.cons (Fr.wire modulator (ringWireIn a))
            (Word.cons (Fr.wire modulator (ringWireIn a)) (Word.nil modulator))))) = ∅ := by
  show keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪
    (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪
      (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪
        (keptFrag modulator modulator modulator (Fr.wire modulator (ringWireIn a)) ∪ ∅))) = ∅
  rw [a_step_of_the_ring_keeps_no_record]
  simp

/-! ## Part 5. A word that keeps no record -/

/-- A wire that keeps no record changes no side. -/
theorem a_wire_that_keeps_no_record_changes_no_side (g : Ctx) (w : Wire g.dims)
    (h : keptFrag g g g (Fr.wire g w) = ∅) (x : St g) (i : Fin (g.dims.1 + 1)) :
    sideAt g.dims g.content i (runWire g.dims w x) = sideAt g.dims g.content i x := by
  by_contra hne
  have hm : i ∈ keptFrag g g g (Fr.wire g w) := (what_a_wire_keeps g w i).mpr ⟨x, hne⟩
  rw [h] at hm
  exact absurd hm (Finset.notMem_empty i)

/-- The same, with the sides counted by the number of the place. -/
theorem a_wire_that_keeps_no_record_leaves_the_sides_as_they_are (g : Ctx) (w : Wire g.dims)
    (h : keptFrag g g g (Fr.wire g w) = ∅) (x : St g) :
    sidesOf g (runWire g.dims w x) = sidesOf g x := by
  funext n
  by_cases hn : n < g.dims.1 + 1
  · have e1 : sidesOf g (runWire g.dims w x) n =
        sideAt g.dims g.content ⟨n, hn⟩ (runWire g.dims w x) := dif_pos hn
    have e2 : sidesOf g x n = sideAt g.dims g.content ⟨n, hn⟩ x := dif_pos hn
    rw [e1, e2]
    exact a_wire_that_keeps_no_record_changes_no_side g w h x ⟨n, hn⟩
  · have e1 : sidesOf g (runWire g.dims w x) n = false := dif_neg hn
    have e2 : sidesOf g x n = false := dif_neg hn
    rw [e1, e2]

/-- A word that keeps no record changes no side. Said of every word; the sides are counted by the
number of the place. -/
theorem a_word_that_keeps_no_record_changes_no_side {h k : Ctx} (W : Word Fr h k) :
    ∀ (x : St h) (y : St k),
      keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag h W = ∅ →
      Executes step W x y → sidesOf k y = sidesOf h x := by
  induction W with
  | nil g =>
    intro x y _ he
    have e : x = y := he
    rw [e]
  | cons f w ih =>
    intro x y hk he
    obtain ⟨z, ⟨_, hz⟩, hw⟩ := he
    cases f with
    | wire w0 =>
      have hk' : keptFrag _ _ _ (Fr.wire _ w0) ∪
          keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag _ w = ∅ := hk
      obtain ⟨hk1, hk2⟩ := Finset.union_eq_empty.mp hk'
      have hz' : z = runWire _ w0 x := hz
      rw [ih z y hk2 hw, hz']
      exact a_wire_that_keeps_no_record_leaves_the_sides_as_they_are _ w0 hk1 x
    | read i =>
      have hk' : keptFrag _ _ _ (Fr.read _ i) ∪
          keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag _ w = ∅ := hk
      obtain ⟨_, hk2⟩ := Finset.union_eq_empty.mp hk'
      have hz' : z = x := hz
      rw [ih z y hk2 hw, hz']

/-- A word that begins and ends in a context and keeps no record changes how no distinction of that
context reads. This is the last sentence of the proposed form of B06, at the level of raw states. -/
theorem a_closed_word_that_keeps_no_record_changes_no_distinction (g : Ctx) (W : Word Fr g g)
    (x y : St g) (hk : keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g W = ∅)
    (he : Executes step W x y) (d : St g → Bool) (hd : APFMark.Inside.Delta g d) : d y = d x := by
  obtain ⟨i, hi⟩ := hd
  rw [hi]
  have h := congrFun (a_word_that_keeps_no_record_changes_no_side W x y hk he) i.val
  exact (dif_pos i.isLt).symm.trans (h.trans (dif_pos i.isLt))

/-- What a wire keeps is the least keeping under which a wire changes no side whose record it does not
keep. -/
theorem what_a_wire_keeps_is_the_least_keeping_under_which_no_unkept_side_changes (g : Ctx)
    (w : Wire g.dims) (K : Set (Fin (g.dims.1 + 1)))
    (h : ∀ i, i ∉ K → ∀ x, sideAt g.dims g.content i (runWire g.dims w x) =
      sideAt g.dims g.content i x) :
    ∀ i, i ∈ keptFrag g g g (Fr.wire g w) → i ∈ K := by
  intro i hi
  by_contra hn
  obtain ⟨x, hx⟩ := (what_a_wire_keeps g w i).mp hi
  exact hx (h i hn x)

/-- Why the keeping is by the sides a wire can change, and not by the marks it leaves: given nothing the
feed-back leaves no mark at the place's own cell, and it can change the place's side. With "the marks
left when given nothing" as what a wire keeps, the feed-back would keep no record and change what is
recorded. -/
theorem given_nothing_the_feed_back_leaves_no_mark_at_the_places_own_cell_and_it_can_change_its_side :
    value ((runWire modulator.dims (feedBack modulator 0 0)
        ((fun _ => Form.blank, fun _ => Form.blank) : St modulator)).1 0) = false ∧
      (0 : Fin (modulator.dims.1 + 1)) ∈
        canChangeSide modulator (runWire modulator.dims (feedBack modulator 0 0)) :=
  ⟨congrArg value (congrFun
      (APFMark.Inside.the_feed_back_leaves_every_cell_of_a_place_as_drawn modulator 0 0
        ((fun _ => Form.blank, fun _ => Form.blank) : St modulator)) 0),
    APFMark.Inside.the_feed_back_can_change_the_side_of_the_place modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside⟩

end APFMark.Words
