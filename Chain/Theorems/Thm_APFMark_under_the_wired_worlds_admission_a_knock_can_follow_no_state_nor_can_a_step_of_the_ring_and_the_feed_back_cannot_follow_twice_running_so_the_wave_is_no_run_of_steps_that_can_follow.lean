/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_under_the_wired_worlds_admission_a_knock_can_follow_no_state_nor_can_a_step_of_the_ring_and_the_feed_back_cannot_follow_twice_running_so_the_wave_is_no_run_of_steps_that_can_follow
title: In the world with wires as its processes, as its admission stands, a knock of the modulator can follow no state, a step of the ring can follow no state, and the feed-back can follow a state only when it could not follow the state before; so the wave is not a run of steps that can follow
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 13:55 Pacific time: "proceed". A direction. No ruling. Target T1 of
 THE ONE PLAN. The check is the one Sib asks for in its message 012 of 13:58 the same day: "Under your
 `follows` a wire that leaves a cell unmarked cannot follow, and the wave does that every other step.
 Please check whether the wave is admitted at all".
 CONSULTED FIRST. Sib's message 012 and its cold-read page of 13:58, in full. This seat's passes 204, 208
 and 209 (the definitions of the wires, of the wired world and of one wire after another, in full; the
 statements of the theorems used). NOT CONSULTED: the seeker seat's Lean for edge M1b; the codebank; the
 papers.
status: every theorem is said of SUPPLIED data: the world with wires as its processes (pass 208) and the
 modulator's context (pass 204). THIS WORLD'S ADMISSION IS A CHOICE OF THIS SEAT: a wire can follow a
 state when its drawing leaves every cell marked. Under that choice the theorems below are a FAILURE of
 the world for target T1, and they correct what pass 209 may have been read as saying: "a knock is one
 process of the context" is true of the type of processes only; the knock is in no state's profile.
 Pass 209's four statements stand as typed. In this world the clause on use is met by fiat. Nothing is
 derived from the declared inputs.
statement: PART 1. After a knock given the cell, the cell inside the mark and the first cell of the ring
 are never both marked; so the knock, as one wire, can follow no state. PART 2. A step of the ring given
 the cell can follow no state. PART 3. With the place's own cell marked, the side given to the ring reads
 marked, so a step of the ring given the side can follow no state, and neither can a knock given the
 side. PART 4. The feed-back can follow exactly the states marked at every cell but the cell inside the
 mark; after it that cell is marked, so the feed-back cannot follow twice running. PART 5. The four
 together.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that edge M1b holds.
-/
import Theorems.Thm_APFMark_wires_compose_so_a_knock_is_one_process_of_the_context_it_changes_what_can_follow_changes_no_side_under_a_kept_record_and_is_the_carriers_quarter_turn

set_option autoImplicit false
namespace APFMark.Wired

open LawsOfForm
open APFMark.Inside (Wire runWire drawCell thenWire knockWire knockIn cellIn sideIn modulator
  readsCell feedBack ringWireIn cellReads)

/-! ## Part 1. A knock given the cell -/

/-- After a knock given the cell, the cell inside the mark and the first cell of the ring are never
both marked: the ring's first cell is a cross over its input, and its input is that cell. -/
theorem after_a_knock_given_the_cell_two_cells_are_never_both_marked (z : St modulator) :
    ¬ (value ((knockIn cellIn z).2 0) = true ∧
      value ((knockIn cellIn z).2 (Fin.succ (0 : Fin 8))) = true) := by
  rintro ⟨h0, h1⟩
  have e := APFMark.Inside.a_knock_given_the_cell_reads_as_the_archives_knock z
  have e0 : value ((knockIn cellIn z).2 0) = !(readsCell z).1 := congrArg Prod.fst e
  have e1 : value ((knockIn cellIn z).2 (Fin.succ (0 : Fin 8))) =
      nor2 (!(readsCell z).1) (settle eightStep (!(readsCell z).1) 3 (readsCell z).2 7) :=
    congrFun (congrArg Prod.snd e) 0
  rw [e0] at h0
  rw [e1, h0] at h1
  exact Bool.noConfusion h1

/-- So a knock given the cell, taken as one wire, can follow no state. -/
theorem a_knock_given_the_cell_can_follow_no_state (z : St modulator) :
    ¬ follows modulator z (knockWire cellIn) := fun h =>
  after_a_knock_given_the_cell_two_cells_are_never_both_marked z
    ⟨(congrArg (fun y : St modulator => value (y.2 0)) (a_knock_is_one_wire cellIn z)).symm.trans
        (h.2 0),
      (congrArg (fun y : St modulator => value (y.2 (Fin.succ (0 : Fin 8))))
        (a_knock_is_one_wire cellIn z)).symm.trans (h.2 (Fin.succ (0 : Fin 8)))⟩

/-! ## Part 2. A step of the ring given the cell -/

/-- What the first cell of the ring reads after one step of the ring wire: a cross over the input set
beside the ring's last cell. -/
theorem what_the_first_cell_of_the_ring_reads_after_a_step (a : Expr) (z : St modulator) :
    value ((runWire modulator.dims (ringWireIn a) z).2 (Fin.succ (0 : Fin 8))) =
      nor2 (eval (cellReads modulator.dims z) a) (value (z.2 (Fin.succ (7 : Fin 8)))) :=
  congrFun
    (APFMark.Inside.one_step_of_the_ring_wire_reads_as_the_archives_ring_step a z) 0

/-- A step of the ring given the cell can follow no state: it leaves the cell inside the mark as it
is, and the ring's first cell is a cross over that cell. -/
theorem a_step_of_the_ring_given_the_cell_can_follow_no_state (z : St modulator) :
    ¬ follows modulator z (ringWireIn cellIn) := by
  intro h
  have h0 : value (z.2 0) = true :=
    (congrArg value
      (APFMark.Inside.one_step_of_the_ring_wire_leaves_the_places_cell_and_the_cell_inside_its_mark
        cellIn z).2).symm.trans (h.2 0)
  have h1 := (what_the_first_cell_of_the_ring_reads_after_a_step cellIn z).symm.trans
    (h.2 (Fin.succ (0 : Fin 8)))
  have hc : eval (cellReads modulator.dims z) cellIn = value (z.2 0) :=
    APFMark.Inside.what_a_cell_off_the_list_reads modulator.dims z 0
  rw [hc, h0] at h1
  exact Bool.noConfusion h1

/-! ## Part 3. The ring given the side -/

/-- With the place's own cell marked, the side given to the ring reads marked. -/
theorem with_the_places_own_cell_marked_the_side_given_to_the_ring_reads_marked (z : St modulator)
    (h : value (z.1 0) = true) : eval (cellReads modulator.dims z) sideIn = true := by
  show (value (z.1 0) || !(value (z.2 0))) = true
  rw [h, Bool.true_or]

/-- A step of the ring given the side can follow no state. -/
theorem a_step_of_the_ring_given_the_side_can_follow_no_state (z : St modulator) :
    ¬ follows modulator z (ringWireIn sideIn) := by
  intro h
  have h0 : value (z.1 0) = true :=
    (congrArg value
      (APFMark.Inside.one_step_of_the_ring_wire_leaves_the_places_cell_and_the_cell_inside_its_mark
        sideIn z).1).symm.trans (h.1 0)
  have h1 := (what_the_first_cell_of_the_ring_reads_after_a_step sideIn z).symm.trans
    (h.2 (Fin.succ (0 : Fin 8)))
  rw [with_the_places_own_cell_marked_the_side_given_to_the_ring_reads_marked z h0] at h1
  exact Bool.noConfusion h1

/-- A knock given the side, taken as one wire, can follow no state: its last step is a step of the
ring from a state whose own cell must be marked. -/
theorem a_knock_given_the_side_can_follow_no_state (z : St modulator) :
    ¬ follows modulator z (knockWire sideIn) := by
  intro h
  have e : runWire modulator.dims (knockWire sideIn) z =
      runWire modulator.dims (ringWireIn sideIn)
        ((runWire modulator.dims (ringWireIn sideIn))^[3]
          (runWire modulator.dims (feedBack modulator 0 0) z)) :=
    a_knock_is_one_wire sideIn z
  have hf : follows modulator
      ((runWire modulator.dims (ringWireIn sideIn))^[3]
        (runWire modulator.dims (feedBack modulator 0 0) z)) (ringWireIn sideIn) :=
    ⟨fun i => (congrArg (fun y : St modulator => value (y.1 i)) e).symm.trans (h.1 i),
      fun j => (congrArg (fun y : St modulator => value (y.2 j)) e).symm.trans (h.2 j)⟩
  exact a_step_of_the_ring_given_the_side_can_follow_no_state _ hf

/-! ## Part 4. The feed-back alone -/

/-- The feed-back can follow exactly the states that are marked at every cell but the cell inside the
mark. -/
theorem the_feed_back_can_follow_exactly_the_states_marked_everywhere_but_inside_the_mark
    (z : St modulator) :
    follows modulator z (feedBack modulator 0 0) ↔
      value (z.1 0) = true ∧ value (z.2 0) = false ∧ ∀ k : Fin 8, value (z.2 k.succ) = true := by
  have g1 : (runWire modulator.dims (feedBack modulator 0 0) z).1 0 = z.1 0 :=
    congrFun (APFMark.Inside.the_feed_back_leaves_every_cell_of_a_place_as_drawn modulator 0 0 z) 0
  have f1 : value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0) = !(value (z.2 0)) :=
    APFMark.Inside.the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
      APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside z
  have f2 : ∀ k : Fin 8,
      value ((runWire modulator.dims (feedBack modulator 0 0) z).2 k.succ) = value (z.2 k.succ) :=
    fun k => congrArg value
      (APFMark.Inside.the_feed_back_leaves_every_other_cell_off_the_list_as_drawn modulator 0 0 z
        k.succ (Fin.succ_ne_zero k))
  constructor
  · intro h
    refine ⟨(congrArg value g1).symm.trans (h.1 0), ?_, fun k => (f2 k).symm.trans (h.2 k.succ)⟩
    have h0 := f1.symm.trans (h.2 0)
    revert h0
    cases value (z.2 0) <;> simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi : i = 0 := Fin.eq_zero i
      rw [hi]
      exact (congrArg value g1).trans h1
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [f1, h2]
        rfl
      · exact (f2 k).trans (h3 k)

/-- So the feed-back cannot follow twice running: where it can follow, it leaves the cell inside the
mark marked, and from there it cannot follow. -/
theorem the_feed_back_cannot_follow_twice_running (z : St modulator)
    (h : follows modulator z (feedBack modulator 0 0)) :
    ¬ follows modulator (runWire modulator.dims (feedBack modulator 0 0) z)
      (feedBack modulator 0 0) := by
  intro h'
  have h2 := ((the_feed_back_can_follow_exactly_the_states_marked_everywhere_but_inside_the_mark
    _).mp h').2.1
  rw [h.2 0] at h2
  exact Bool.noConfusion h2

/-! ## Part 5. Together -/

/-- Under this world's admission the wave is no run of steps that can follow: a knock can follow no
state, whichever of the two inputs the ring is given; a step of the ring can follow no state; and the
feed-back cannot follow twice running. -/
theorem under_this_worlds_admission_the_wave_is_no_run_of_steps_that_can_follow :
    (∀ z : St modulator, ¬ follows modulator z (knockWire cellIn)) ∧
      (∀ z : St modulator, ¬ follows modulator z (knockWire sideIn)) ∧
      (∀ z : St modulator, ¬ follows modulator z (ringWireIn cellIn)) ∧
      (∀ z : St modulator, ¬ follows modulator z (ringWireIn sideIn)) ∧
      ∀ z : St modulator, follows modulator z (feedBack modulator 0 0) →
        ¬ follows modulator (runWire modulator.dims (feedBack modulator 0 0) z)
          (feedBack modulator 0 0) :=
  ⟨a_knock_given_the_cell_can_follow_no_state, a_knock_given_the_side_can_follow_no_state,
    a_step_of_the_ring_given_the_cell_can_follow_no_state,
    a_step_of_the_ring_given_the_side_can_follow_no_state,
    the_feed_back_cannot_follow_twice_running⟩

end APFMark.Wired
