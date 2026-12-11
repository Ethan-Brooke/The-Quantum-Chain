/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_turns_made_by_running_the_rule_meet_the_second_and_third_parts_of_the_continuity_clause
title: Where turns can be done one after another, undone, and reach every state from one, the continuity clause at a fineness follows from its first part; the turns made by running the rule forwards and backwards are such; one cycle carries the two headings' parts of a pattern along the first axis two hops apart; and carrying the two components of a held state apart by a step is a common turn and a turn of one component against the other
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 20:05 HST: "yes", to this seat's question "Shall I test that reading
 against the clause's other two parts?" A direction; no ruling.
 Def_APFPaper6_TurnsMadeByRunningTheRule (this pass), SUPPLIED.
 Def_APFPaper5_K3_ContinuityAtResolution and Def_APFPaper5_K3_Continuity (this seat, 2026-11-12 to
 14): the clause. Def_APFPaper5_K3_TwoComponents: commonTurn and relativeTurn. The theorem file of
 pass 139. The machine run of this pass on rings.
consumes_inputs: none.
statement: (the_clause_from_its_first_part_where_turns_compose_undo_and_reach_from_one_state) if
 the admissible turns done one after another are admissible, every admissible turn is undone by
 one, and every state is reached from one state by one, then a relation number that ranges over an
 interval at a fineness meets the whole clause at that fineness.
 (running_more_and_then_more_is_running_more, running_more_is_undone_by_running_back,
 every_count_is_reached_from_none) the turns made by running the rule are such, on the count of
 cycles run. (the_clause_for_turns_made_by_running_the_rule) so for any relation number on the count
 of cycles run, the clause at a fineness follows from its first part.
 (the_clause_to_any_fineness_for_turns_made_by_running_the_rule) and so does the clause to any
 fineness, for a family numbered by size. (a_record_along_the_second_axis_doubles_a_pattern_along_the_first,
 a_record_along_the_third_axis_doubles_a_pattern_along_the_first,
 a_record_along_the_first_axis_carries_the_two_parts_apart) what each record does to a pattern that
 is the same along the second and third axes. (one_cycle_carries_the_two_parts_two_hops_apart) one
 cycle of the model takes such a pattern to thirty-two times: the forward part of the number two
 hops back, plus the backward part of the number two hops on.
 (the_two_parts_read_in_the_K_layer) read as pass 133 reads a number, the forward part is twice
 component A with nothing for B, and the backward part twice component B with nothing for A.
 (carrying_the_two_components_apart_is_a_common_turn_and_a_turn_of_one_against_the_other) for a
 step (c, s) with c c + s s = 1, partsCarriedApart c s h is relativeTurn by the step taken twice,
 of commonTurn by the step taken backwards, of h.
reading: on a wave along the first axis the part two hops back is the part here turned back by
 twice the wave's step, and the part two hops on is the part here turned on by it. So a cycle is,
 up to a common turn, a turn of component B against component A by four times the wave number.
 Cycles forwards and backwards are then turns that compose, undo, and reach every state of the
 family from one.
not_claimed: THE FIRST PART OF THE CLAUSE for the relation number on a wave: by machine and by hand
 in this pass; this seat's sandbox has no cosine. THAT RUNNING THE RULE ON A WAVE IS AN ADMISSIBLE
 TURN: not ruled. That the theorem on whole-number patterns holds of a wave with real numbers: by
 machine and by hand. Anything for a number that travels along its own direction, which the rule
 does not turn. A chance. Born. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_TurnsMadeByRunningTheRule
import Theorems.Thm_APFPaper6_the_model_of_the_rule_is_the_rule_on_file_with_a_doubling_at_each_record_straight_on
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace APFPaper6.TurnRule3
open APFPaper5.K3

universe u

theorem the_clause_from_its_first_part_where_turns_compose_undo_and_reach_from_one_state
    {S : Type u} (rel : S → ℝ) (lo hi delta : ℝ) (Adm : Set (S → S)) (s0 : S)
    (hcomp : ∀ f ∈ Adm, ∀ g ∈ Adm, (fun s => f (g s)) ∈ Adm) (hundo : TurnsLoseNothing Adm)
    (hreach : ∀ s : S, ∃ f ∈ Adm, f s0 = s) (hr : RangesAtResolution rel lo hi delta) :
    ContinuityAtResolution rel lo hi delta Adm := by
  refine ⟨hr, ?_, hundo⟩
  intro s t h1 h2
  obtain ⟨s', hs'⟩ := hr.2 t h1 h2
  obtain ⟨f1, hf1, e1⟩ := hreach s'
  obtain ⟨f2, hf2, e2⟩ := hreach s
  obtain ⟨g, hg, eg⟩ := hundo f2 hf2
  refine ⟨fun x => f1 (g x), hcomp f1 hf1 g hg, ?_⟩
  show |rel (f1 (g s)) - t| ≤ delta
  rw [← e2, eg, e1]
  exact hs'

theorem running_more_and_then_more_is_running_more :
    ∀ f ∈ runTurns, ∀ g ∈ runTurns, (fun s => f (g s)) ∈ runTurns := by
  rintro f ⟨m, rfl⟩ g ⟨k, rfl⟩
  refine ⟨k + m, ?_⟩
  funext j
  simp only [runMore]
  ring

theorem running_more_is_undone_by_running_back : TurnsLoseNothing runTurns := by
  rintro f ⟨m, rfl⟩
  refine ⟨runMore (-m), ⟨-m, rfl⟩, fun s => ?_⟩
  simp only [runMore]
  ring

theorem every_count_is_reached_from_none : ∀ j : ℤ, ∃ f ∈ runTurns, f 0 = j := by
  intro j
  refine ⟨runMore j, ⟨j, rfl⟩, ?_⟩
  simp only [runMore]
  ring

theorem the_clause_for_turns_made_by_running_the_rule (rel : ℤ → ℝ) (lo hi delta : ℝ)
    (hr : RangesAtResolution rel lo hi delta) : ContinuityAtResolution rel lo hi delta runTurns :=
  the_clause_from_its_first_part_where_turns_compose_undo_and_reach_from_one_state rel lo hi delta
    runTurns 0 running_more_and_then_more_is_running_more running_more_is_undone_by_running_back
    every_count_is_reached_from_none hr

theorem the_clause_to_any_fineness_for_turns_made_by_running_the_rule (rel : ℕ → ℤ → ℝ) (lo hi : ℝ)
    (h : ∀ delta : ℝ, 0 < delta → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → RangesAtResolution (rel n) lo hi delta) :
    ContinuityToAnyFineness (fun _ : ℕ => ℤ) rel lo hi (fun _ => runTurns) := by
  intro delta hd
  obtain ⟨N, hN⟩ := h delta hd
  exact ⟨N, fun n hn => the_clause_for_turns_made_by_running_the_rule (rel n) lo hi delta (hN n hn)⟩

theorem a_record_along_the_second_axis_doubles_a_pattern_along_the_first (F : ℤ → Num4) :
    recordF 1 (alongFirst F) = alongFirst (fun t => nscale 2 (F t)) := by
  funext x
  ext <;> simp only [recordF, alongFirst, hopBack, hopOn, numPlus, numMinus, nscale] <;> ring

theorem a_record_along_the_third_axis_doubles_a_pattern_along_the_first (F : ℤ → Num4) :
    recordF 2 (alongFirst F) = alongFirst (fun t => nscale 2 (F t)) := by
  funext x
  ext <;> simp only [recordF, alongFirst, hopBack, hopOn, numPlus, numMinus, nscale] <;> ring

theorem a_record_along_the_first_axis_carries_the_two_parts_apart (F : ℤ → Num4) :
    recordF 0 (alongFirst F) =
      alongFirst (fun t => numPlus (forwardPart (F (t - 1))) (backwardPart (F (t + 1)))) := by
  funext x
  rfl

theorem one_cycle_carries_the_two_parts_two_hops_apart (F : ℤ → Num4) (x : V3) :
    runF [1, 2, 2, 1, 0, 0] (alongFirst F) x =
      nscale 32 (numPlus (forwardPart (F (x.x - 2))) (backwardPart (F (x.x + 2)))) := by
  have e1 : x.x - 1 - 1 = x.x - 2 := by ring
  have e2 : x.x + 1 + 1 = x.x + 2 := by ring
  have e3 : x.x - 1 + 1 = x.x := by ring
  have e4 : x.x + 1 - 1 = x.x := by ring
  simp only [runF, a_record_along_the_second_axis_doubles_a_pattern_along_the_first,
    a_record_along_the_third_axis_doubles_a_pattern_along_the_first,
    a_record_along_the_first_axis_carries_the_two_parts_apart, alongFirst, e1, e2, e3, e4]
  ext <;>
    simp only [forwardPart, backwardPart, numPlus, numMinus, nscale, sideOf, axisUnit, qmul] <;>
    ring

theorem the_two_parts_read_in_the_K_layer (q : Num4) :
    heldOfNum (forwardPart q) = ⟨2 * (heldOfNum q).a1, 2 * (heldOfNum q).a2, 0, 0⟩ ∧
      heldOfNum (backwardPart q) = ⟨0, 0, 2 * (heldOfNum q).b1, 2 * (heldOfNum q).b2⟩ := by
  constructor <;> ext <;>
    simp only [heldOfNum, heldOf, forwardPart, backwardPart, numPlus, numMinus, sideOf, axisUnit,
      qmul] <;>
    push_cast <;>
    ring

theorem carrying_the_two_components_apart_is_a_common_turn_and_a_turn_of_one_against_the_other
    (c s : ℝ) (hu : c * c + s * s = 1) (h : Held2) :
    partsCarriedApart c s h = relativeTurn (c * c - s * s) (2 * c * s) (commonTurn c (-s) h) := by
  ext
  · simp only [partsCarriedApart, relativeTurn, commonTurn]
    ring
  · simp only [partsCarriedApart, relativeTurn, commonTurn]
    ring
  · simp only [partsCarriedApart, relativeTurn, commonTurn]
    linear_combination (-(c * h.b1 - s * h.b2)) * hu
  · simp only [partsCarriedApart, relativeTurn, commonTurn]
    linear_combination (-(s * h.b1 + c * h.b2)) * hu

end APFPaper6.TurnRule3
