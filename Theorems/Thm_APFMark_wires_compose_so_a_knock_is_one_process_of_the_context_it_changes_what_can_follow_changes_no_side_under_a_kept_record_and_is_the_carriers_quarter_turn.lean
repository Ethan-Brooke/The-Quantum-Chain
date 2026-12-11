/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_wires_compose_so_a_knock_is_one_process_of_the_context_it_changes_what_can_follow_changes_no_side_under_a_kept_record_and_is_the_carriers_quarter_turn
title: Wires compose, so a knock of the modulator is one process of the context; with the ring settled it changes what can follow, with the side's record kept it changes no side, and on the two outputs read as signs it is the carrier's quarter turn
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 13:48 Pacific time: "proceed". A direction. No ruling. Target T1 of
 THE ONE PLAN. The map's words for edge M1b's target, from the seeker seat's MAP_SECTION as read on
 2026-11-26: "one original admitted action, changed continuation fact and same-action carrier survival".
 CONSULTED FIRST. Edge M1b's five premises, word for word, from Sib's round-1 page in the project. This
 seat's passes 204, 207 and 208. NOT CONSULTED: the seeker seat's Lean for M1b; the codebank.
status: every theorem is said of SUPPLIED data: the world with wires as its processes (pass 208), the
 modulator's context (pass 204), the readings as signs and the carrier (pass 207). THIS IS NOT EDGE M1b.
 M1b's premises speak of the original occupant's own run, an action square and a Held carrier in the
 seeker seat's terms, and none of those objects is in this tree. What is shown is the shape of M1b's
 target in a supplied world: one process, a changed fact of what can follow, no changed side, and the
 same process read on the carrier. In this world the clause on use is met by fiat. Nothing is derived from the declared inputs.
statement: PART 1. What a replaced expression draws; one wire after another is a wire; a knock is one
 wire and no protocol. PART 2. With the ring settled a knock changes one of the two outputs, changes
 what can follow, and a probe of a cell off the list tells the state before from the state after.
 PART 3. The four things together.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that edge M1b holds.
-/
import Definitions.Def_APFMark_OneWireAfterAnother
import Theorems.Thm_APFMark_the_world_of_marks_with_wires_as_its_processes_meets_the_declared_forms_it_has_the_same_physical_states_and_the_feed_back_is_a_process_of_the_context_and_no_protocol
import Theorems.Thm_APFMark_a_knock_of_the_modulator_read_as_signs_is_the_carriers_quarter_turn_knocking_two_together_changes_none_of_the_carriers_records_and_knocking_one_alone_changes_a_cross_term

set_option autoImplicit false
namespace APFMark.Wired

open LawsOfForm
open APFMark.Inside (Wire runWire drawCell substExpr thenWire knockWire knockIn cellIn modulator
  readsCell feedBack ringWireIn outputsAsCoords)

/-! ## Part 1. Wires compose -/

/-- What a replaced expression draws on a state is what the expression draws on the state the wire
makes. -/
theorem what_a_replaced_expression_draws (dims : Nat × Nat) (w : Wire dims)
    (z : APFMark.Listed.St dims) (e : Expr) :
    drawCell dims z (substExpr dims w e) = drawCell dims (runWire dims w z) e := by
  induction e with
  | blank => rfl
  | var n =>
    by_cases h : n < dims.1 + 1
    · have e1 : substExpr dims w (.var n) = w.1 ⟨n, h⟩ := dif_pos h
      have e2 : drawCell dims (runWire dims w z) (.var n) = (runWire dims w z).1 ⟨n, h⟩ :=
        dif_pos h
      rw [e1, e2]
      rfl
    · by_cases h' : n - (dims.1 + 1) < dims.2 + 1
      · have e1 : substExpr dims w (.var n) = w.2 ⟨n - (dims.1 + 1), h'⟩ :=
          (dif_neg h).trans (dif_pos h')
        have e2 : drawCell dims (runWire dims w z) (.var n) =
            (runWire dims w z).2 ⟨n - (dims.1 + 1), h'⟩ := (dif_neg h).trans (dif_pos h')
        rw [e1, e2]
        rfl
      · have e1 : substExpr dims w (.var n) = Expr.blank := (dif_neg h).trans (dif_neg h')
        have e2 : drawCell dims (runWire dims w z) (.var n) = Form.blank :=
          (dif_neg h).trans (dif_neg h')
        rw [e1, e2]
        rfl
  | cross a ih => exact congrArg Form.cross ih
  | beside a b iha ihb => exact congrArg₂ Form.beside iha ihb

/-- One wire after another is a wire: it makes of a state what the second makes of what the first
makes. -/
theorem one_wire_after_another_is_a_wire (dims : Nat × Nat) (w1 w2 : Wire dims)
    (z : APFMark.Listed.St dims) :
    runWire dims (thenWire dims w1 w2) z = runWire dims w2 (runWire dims w1 z) :=
  Prod.ext (funext fun i => what_a_replaced_expression_draws dims w1 z (w2.1 i))
    (funext fun j => what_a_replaced_expression_draws dims w1 z (w2.2 j))

/-- A knock of the modulator is one wire: one process of the context. -/
theorem a_knock_is_one_wire (a : Expr) (z : St modulator) :
    runWire modulator.dims (knockWire a) z = knockIn a z :=
  (one_wire_after_another_is_a_wire modulator.dims (feedBack modulator 0 0) _ z).trans
    ((one_wire_after_another_is_a_wire modulator.dims (ringWireIn a) _ _).trans
      ((one_wire_after_another_is_a_wire modulator.dims (ringWireIn a) _ _).trans
        (one_wire_after_another_is_a_wire modulator.dims (ringWireIn a) (ringWireIn a) _)))

/-- And it is no protocol: a protocol sets something beside the listed cell, and the knock leaves it
as it is. -/
theorem a_knock_is_no_protocol (a : Expr) : knockWire a ∉ protocols modulator := by
  rintro ⟨r, h⟩
  have h0 : (knockWire a).1 0 = (APFMark.Inside.prWire modulator.dims r).1 0 :=
    congrFun (congrArg Prod.fst h) 0
  have h1 : (knockWire a).1 0 = Expr.var 0 := rfl
  rw [h1] at h0
  exact Expr.noConfusion h0

/-! ## Part 2. A knock changes what can follow -/

/-- With the ring settled, a knock changes one of the two outputs. -/
theorem with_the_ring_settled_a_knock_changes_one_of_the_two_outputs (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    (readsCell (knockIn cellIn z)).2 3 ≠ (readsCell z).2 3 ∨
      (readsCell (knockIn cellIn z)).2 7 ≠ (readsCell z).2 7 := by
  obtain ⟨_, h3, h7⟩ :=
    APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z hz
  rw [h3, h7]
  generalize (readsCell z).2 3 = p
  generalize (readsCell z).2 7 = q
  cases p <;> cases q <;> decide

/-- So a knock changes what can follow: the state after has another profile than the state before. -/
theorem with_the_ring_settled_a_knock_changes_what_can_follow (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    follows modulator z ≠ follows modulator (knockIn cellIn z) := by
  intro h
  obtain ⟨_, h2⟩ :=
    (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell modulator z
      (knockIn cellIn z)).mp h
  rcases with_the_ring_settled_a_knock_changes_one_of_the_two_outputs z hz with hc | hc
  · exact hc (h2 (Fin.succ (3 : Fin 8))).symm
  · exact hc (h2 (Fin.succ (7 : Fin 8))).symm

/-- A probe of a cell off the list tells the state before a knock from the state after: it can follow
one and not the other. No place reads that cell. -/
theorem with_the_ring_settled_a_probe_off_the_list_tells_before_a_knock_from_after
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    ∃ j : Fin (modulator.dims.2 + 1), ¬ (follows modulator z (probeOffList modulator j) ↔
      follows modulator (knockIn cellIn z) (probeOffList modulator j)) := by
  have key : ∀ j : Fin (modulator.dims.2 + 1),
      (follows modulator z (probeOffList modulator j) ↔
        follows modulator (knockIn cellIn z) (probeOffList modulator j)) →
      value ((knockIn cellIn z).2 j) = value (z.2 j) := fun j hiff =>
    Bool.eq_iff_iff.mpr
      ((the_probe_of_a_cell_off_the_list_can_follow_exactly_when_that_cell_is_marked modulator j
        (knockIn cellIn z)).symm.trans (hiff.symm.trans
          (the_probe_of_a_cell_off_the_list_can_follow_exactly_when_that_cell_is_marked modulator
            j z)))
  rcases with_the_ring_settled_a_knock_changes_one_of_the_two_outputs z hz with hc | hc
  · exact ⟨Fin.succ (3 : Fin 8), fun hiff => hc (key _ hiff)⟩
  · exact ⟨Fin.succ (7 : Fin 8), fun hiff => hc (key _ hiff)⟩

/-! ## Part 3. The four things together -/

/-- In the world with wires as its processes, with the ring settled and the side's record kept: a
knock is one process of the context; it changes what can follow; it changes no side; and on the two
outputs read as signs it is the carrier's quarter turn. -/
theorem a_knock_is_one_process_that_changes_what_can_follow_and_no_side_and_is_the_carriers_quarter_turn
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z))
    (hk : value (z.1 0) = true) :
    runWire modulator.dims (knockWire cellIn) z = knockIn cellIn z ∧
      follows modulator z ≠ follows modulator (knockIn cellIn z) ∧
      sideAt modulator.dims modulator.content 0 (knockIn cellIn z) =
        sideAt modulator.dims modulator.content 0 z ∧
      outputsAsCoords (knockIn cellIn z) = APFPaper5.K3.coordQuarter (outputsAsCoords z) :=
  ⟨a_knock_is_one_wire cellIn z, with_the_ring_settled_a_knock_changes_what_can_follow z hz,
    (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn z hk 1).trans
      (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn z hk
        0).symm,
    APFMark.Inside.with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs z
      hz⟩

end APFMark.Wired
