/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_the_Seekers_dispatch_checked_here_either_tick_of_the_tied_grid_runs_from_every_state_and_keeps_no_record_and_the_two_ways_blocks_commute_so_the_two_schedules_end_alike
title: The Seeker's dispatch counterexample, checked at this seat from the tree: either tick of the tied grid
 runs from every state and keeps no record, and three ticks of the first way commute with three of the second,
 so the schedules F S S S and S S F S end in one field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's packet `dispatch` of 7 December 2026 (RESULT.md and MSG_seeker_017): in
 the tied grid both tick guards are True, appending either tick keeps the address set, and two schedules that
 differ only in which way moves first reach one raw state (Seeker.Dispatch.noSelection, completeBoth). His
 replay archive is over the connector's limit and was not built here; this file checks the same points from
 the tree's own definitions. Sib's row 453 (order with no clock, statement 4): moves of two rings that do not
 read each other come in either order to one state. The author to this seat, 2026-12-07 11:03 Pacific: "Let's
 check in on latest from seeker". A direction; not a ruling.
status: PROVED, of the tree's definitions of the tied grid (Def_APFPaper6_TheTieAsAWord) and the two ways on the
 grid, with the tree's theorem that the two ways' ticks come to the same in either order. No definition is
 added.
statement: in words.
 1. Either tick of the tied grid runs from every state: its guard is True.
 2. Neither tick keeps a record: each is billed nothing.
 3. Three ticks of the first way, on any three axes, commute with three ticks of the second, on any three.
 4. So the schedules F S S S and S S F S, each letter three ticks of that way, end in one field from every
    field.
note: Statement 4 is the field-level core of the Seeker's completeBoth: which way moves first leaves no trace in
 the field reached, and no record. It is the grid's case of Sib's row 453, statement 4. What would make the
 order a fact is a coupling under which the grid's move reads the ring, which no fragment of the tied grid
 has. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheTieAsAWord
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair

set_option autoImplicit false

namespace APFOne.DispatchCheck

open APFPaper6

/-- **1. Either tick of the tied grid runs from every state.** -/
theorem either_tick_runs_from_every_state (c : TiedGrid.Ctx) (x : TiedGrid.St) :
    TiedGrid.runs (TiedGrid.Fr.tick1 c) x ∧ TiedGrid.runs (TiedGrid.Fr.tick2 c) x :=
  ⟨trivial, trivial⟩

/-- **2. Neither tick keeps a record.** -/
theorem neither_tick_keeps_a_record (c : TiedGrid.Ctx) :
    TiedGrid.kf (TiedGrid.Fr.tick1 c) = ∅ ∧ TiedGrid.kf (TiedGrid.Fr.tick2 c) = ∅ :=
  ⟨rfl, rfl⟩

/-- A tick of the first way and a tick of the second commute, on any axes. -/
theorem a_tick_of_each_way_commute (k l : Fin 3) :
    Function.Commute (TwoWaysGrid.tickFirst k) (TwoWaysGrid.tickSecond l) := fun Ψ =>
  TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order k l Ψ

/-- **3. Three ticks of the first way commute with three of the second, on any axes.** -/
theorem three_ticks_of_each_way_commute (k₁ k₂ k₃ l₁ l₂ l₃ : Fin 3) :
    Function.Commute
      (TwoWaysGrid.tickFirst k₃ ∘ TwoWaysGrid.tickFirst k₂ ∘ TwoWaysGrid.tickFirst k₁)
      (TwoWaysGrid.tickSecond l₃ ∘ TwoWaysGrid.tickSecond l₂ ∘ TwoWaysGrid.tickSecond l₁) := by
  have h : ∀ k : Fin 3, Function.Commute (TwoWaysGrid.tickFirst k)
      (TwoWaysGrid.tickSecond l₃ ∘ TwoWaysGrid.tickSecond l₂ ∘ TwoWaysGrid.tickSecond l₁) := fun k =>
    ((a_tick_of_each_way_commute k l₃).comp_right
      ((a_tick_of_each_way_commute k l₂).comp_right (a_tick_of_each_way_commute k l₁)))
  exact (h k₃).comp_left ((h k₂).comp_left (h k₁))

/-- **4. The schedules F S S S and S S F S end in one field**, each letter three ticks of that way, the
first way's block on axes `k₁ k₂ k₃` and each of the second way's blocks on axes `l₁ l₂ l₃`. -/
theorem the_two_schedules_end_in_one_field (k₁ k₂ k₃ l₁ l₂ l₃ : Fin 3) (Ψ : TwoWaysGrid.JField) :
    let F := TwoWaysGrid.tickFirst k₃ ∘ TwoWaysGrid.tickFirst k₂ ∘ TwoWaysGrid.tickFirst k₁
    let S := TwoWaysGrid.tickSecond l₃ ∘ TwoWaysGrid.tickSecond l₂ ∘ TwoWaysGrid.tickSecond l₁
    S (S (S (F Ψ))) = S (F (S (S Ψ))) := by
  intro F S
  have h := three_ticks_of_each_way_commute k₁ k₂ k₃ l₁ l₂ l₃
  have e1 : F (S (S Ψ)) = S (F (S Ψ)) := h (S Ψ)
  have e2 : F (S Ψ) = S (F Ψ) := h Ψ
  rw [e1, e2]

end APFOne.DispatchCheck
