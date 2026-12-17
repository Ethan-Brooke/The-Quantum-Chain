/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 750; research, record 196)
name: APFOne_the_gauge_principle_forced_a_tick_carries_a_turn_made_place_by_place_only_through_links_turned_by_the_difference_and_unchanged_links_only_where_the_turn_is_alike_across_a_step
title: The gauge principle, forced: the tick carries a turn made place by place only through the links turned by the
 difference of the counts, and unchanged links carry it only where the turn is alike across each step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 07:16 Pacific: "Proceed.", after his word to Sib of 07:09 to finish the
 to-do list. Sib's To-do, revision 60, item B34: the gauge principle from rows 421 to 424 (pass 415's offer: links
 carry what no end sees, place by place). Used: the tick through links and the turn at each place (Sib's
 definitions); Sib's statement 4 there, that the tick through the turned links carries the turn made place by
 place; and the quarter-turn one world's theorem that no turn changes a loop count.
status: PROVED for the grid's tick through quarter-turn links as supplied; research row under record 196. No claim
 beyond the statement.
statement: (1) What a lone unit sends across a step, turned by a count, tells the count. (2) If the tick through
 links lnk' carries the turn g made place by place for a lone unit at b, then lnk' at b is lnk turned there: lnk b +
 g (ahead k b) - g b. (3) So the only links through which the tick carries g for every field are the turned links.
 (4) Both halves: the tick through lnk' carries g for every field exactly when lnk' is lnk turned by g. (5) Unchanged
 links carry g exactly when g is alike across every step along the axis. (6) So the grid's own tick, at even links,
 sees a turn made place by place that differs across one step: some field tells it. (7) For a whole set of links:
 every axis's tick carries g through L' exactly when L' is L turned by g, and the turned links keep every loop count.
 (8) Two sets of links have the same loop count on every square exactly when, for some turn made place by place,
 every axis's tick through the one carries that turn of the field through the other.
note: What it means. Row 423 shows a turn made place by place is unseen by the field's end. This file shows the tick
 does not take such a turn for free: through unchanged links it sees any turn that differs across a step (5, 6), and
 it carries the turn through exactly one change of links, the difference of the counts (3, 4). What the turn changes
 in the links no loop count sees (7); and, through the quarter-turn one world's theorem that two ways of linking are
 one turn apart exactly when their loop counts agree, what a set of links carries beyond its loop counts is exactly
 such a turn (8). So row 424's premise, that links carry the turn, is no further choice once a turn made place by place is to
 be carried by the tick at all: the change of links is forced, and forced to be the one row 424 uses. WHAT IT DOES
 NOT SHOW. That a turn made place by place must be carried by the tick: that is the demand of the gauge principle,
 and it stays the guide, not a theorem. That the links are electromagnetism; any group beyond quarter turns; any
 dynamics of the links. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_no_turn_changes_a_loop_count_and_a_loop_of_any_count_but_nought_is_seen_by_what_can_follow
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought_and_at_such_a_state_what_can_follow_is_the_one_worlds

set_option autoImplicit false

namespace APFOne.GaugeForced

open APFPaper6.TurnRule3 APFSib.Links APFPaper6.MarkGrid

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp [ahead, behind]
  · simp [ahead, behind]
  · simp [ahead, behind]
  · omega

/-- 1. What a lone unit sends across a step, turned, tells the count of the turn. -/
theorem the_relayed_unit_turned_tells_the_count (a b : ZMod 4)
    (hr : (iPow a (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩)).r =
      (iPow b (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩)).r)
    (hx : (iPow a (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩)).x =
      (iPow b (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩)).x) : a = b := by
  revert hr hx
  revert a b
  decide

/-- 2. The tick through some links carries a turn made place by place, for a lone unit at one place,
only if the link on the step out of that place is the turned link there. -/
theorem a_lone_unit_fixes_the_link_on_the_step_out_of_its_place (k : Fin 3) (g lnk lnk' : V3 → ZMod 4)
    (b : V3)
    (h : tickThrough k lnk' (turnAtEach g (onlyAt b ⟨1, 0, 0, 0⟩)) =
      turnAtEach g (tickThrough k lnk (onlyAt b ⟨1, 0, 0, 0⟩))) :
    lnk' b = turnLinks k g lnk b := by
  have e := congrFun h (ahead k b)
  have e2 : trueFrom (iPow (lnk' b + g b) (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩))
      (iPow (-(lnk' (ahead k b)))
        (APFPaper6.MarkWorld.relay (iPow (g (ahead k (ahead k b)))
          (onlyAt b ⟨1, 0, 0, 0⟩ (ahead k (ahead k b)))))) =
      trueFrom (iPow (g (ahead k b) + lnk b) (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩))
        (iPow (g (ahead k b)) (iPow (-(lnk (ahead k b)))
          (APFPaper6.MarkWorld.relay (onlyAt b ⟨1, 0, 0, 0⟩ (ahead k (ahead k b)))))) := by
    have hb : onlyAt b ⟨1, 0, 0, 0⟩ b = ⟨1, 0, 0, 0⟩ := by simp [onlyAt]
    simp only [tickThrough, turnAtEach, behind_ahead, hb] at e
    rw [relay_iPow, ← iPow_add, iPow_trueFrom, ← iPow_add] at e
    exact e
  have hr := congrArg Num4.r e2
  have hx := congrArg Num4.x e2
  simp only [trueFrom] at hr hx
  have hc := the_relayed_unit_turned_tells_the_count _ _ hr hx
  simp only [turnLinks]
  rw [eq_sub_iff_add_eq, hc]
  exact add_comm _ _

/-- 3. **The only links through which the tick carries a turn made place by place are the links turned by
the difference of the counts.** -/
theorem the_only_links_that_carry_a_turn_made_place_by_place_are_the_turned_links (k : Fin 3)
    (g lnk lnk' : V3 → ZMod 4)
    (h : ∀ ψ : V3 → Num4, tickThrough k lnk' (turnAtEach g ψ) = turnAtEach g (tickThrough k lnk ψ)) :
    lnk' = turnLinks k g lnk := by
  funext b
  exact a_lone_unit_fixes_the_link_on_the_step_out_of_its_place k g lnk lnk' b (h _)

/-- 4. **The gauge principle, both halves.** The tick through links `lnk'` carries the turn `g` made place by
place, for every field, exactly when `lnk'` is `lnk` turned by the difference of the counts. -/
theorem the_tick_carries_a_turn_made_place_by_place_exactly_through_the_turned_links (k : Fin 3)
    (g lnk lnk' : V3 → ZMod 4) :
    (∀ ψ : V3 → Num4, tickThrough k lnk' (turnAtEach g ψ) = turnAtEach g (tickThrough k lnk ψ)) ↔
      lnk' = turnLinks k g lnk := by
  constructor
  · exact the_only_links_that_carry_a_turn_made_place_by_place_are_the_turned_links k g lnk lnk'
  · rintro rfl ψ
    exact the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g lnk ψ

/-- 5. **Unchanged links carry a turn made place by place exactly where the turn is alike across every step
along the axis.** -/
theorem unchanged_links_carry_a_turn_made_place_by_place_exactly_when_it_is_alike_across_each_step
    (k : Fin 3) (g lnk : V3 → ZMod 4) :
    (∀ ψ : V3 → Num4, tickThrough k lnk (turnAtEach g ψ) = turnAtEach g (tickThrough k lnk ψ)) ↔
      ∀ p, g (ahead k p) = g p := by
  rw [the_tick_carries_a_turn_made_place_by_place_exactly_through_the_turned_links]
  constructor
  · intro h p
    have e := congrFun h p
    simp only [turnLinks] at e
    have h2 : lnk p + 0 = lnk p + (g (ahead k p) - g p) := by
      rw [add_zero, ← add_sub_assoc]
      exact e
    exact sub_eq_zero.mp (add_left_cancel h2).symm
  · intro h
    funext p
    simp [turnLinks, h p]

/-- 6. **The grid's own tick sees a turn made place by place that differs across one step.** -/
theorem the_grids_tick_sees_a_turn_that_differs_across_a_step (k : Fin 3) (g : V3 → ZMod 4) (p : V3)
    (hp : g (ahead k p) ≠ g p) :
    ∃ ψ : V3 → Num4, tickField k (turnAtEach g ψ) ≠ turnAtEach g (tickField k ψ) := by
  have hnot : ¬ ∀ ψ : V3 → Num4, tickField k (turnAtEach g ψ) = turnAtEach g (tickField k ψ) := by
    intro hall
    have h : ∀ ψ : V3 → Num4,
        tickThrough k (fun _ => 0) (turnAtEach g ψ) = turnAtEach g (tickThrough k (fun _ => 0) ψ) := by
      intro ψ
      rw [at_even_links_the_tick_through_links_is_the_grids_tick,
        at_even_links_the_tick_through_links_is_the_grids_tick]
      exact hall ψ
    exact hp ((unchanged_links_carry_a_turn_made_place_by_place_exactly_when_it_is_alike_across_each_step
      k g _).mp h p)
  exact not_forall.mp hnot

/-- 7. **Assembled, for a whole set of links.** Every axis's tick carries the turn `g` made place by place
through the links `L'`, for every field, exactly when `L'` is `L` turned; and so turned, every loop count is
kept. -/
theorem the_gauge_principle_forced (g : V3 → ZMod 4) (L L' : APFOne.Quarter.LinksQ) :
    ((∀ k : Fin 3, ∀ ψ : V3 → Num4,
        tickThrough k (L' k) (turnAtEach g ψ) = turnAtEach g (tickThrough k (L k) ψ)) ↔
      L' = APFOne.Quarter.turnLinksAll g L) ∧
    ∀ k k' : Fin 3, ∀ q : V3,
      APFOne.Quarter.loopCount (APFOne.Quarter.turnLinksAll g L) k k' q = APFOne.Quarter.loopCount L k k' q := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun k k' q => APFOne.Quarter.a_loop_count_after_the_links_are_turned g L k k' q⟩
  · funext k
    exact the_only_links_that_carry_a_turn_made_place_by_place_are_the_turned_links k g (L k) (L' k) (h k)
  · rintro rfl k ψ
    exact the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g (L k) ψ

/-- 8. **What links carry beyond their loop counts is exactly a turn made place by place.** Two sets of links
have the same loop count on every square exactly when one is the other turned by some count at each place; and
then every axis's tick through the one carries that turn of the field through the other. -/
theorem what_links_carry_beyond_their_loop_counts_is_a_turn_made_place_by_place (L L' : APFOne.Quarter.LinksQ) :
    (∀ k k' : Fin 3, ∀ q : V3, APFOne.Quarter.loopCount L' k k' q = APFOne.Quarter.loopCount L k k' q) ↔
      ∃ g : V3 → ZMod 4, ∀ k : Fin 3, ∀ ψ : V3 → Num4,
        tickThrough k (L' k) (turnAtEach g ψ) = turnAtEach g (tickThrough k (L k) ψ) := by
  rw [← APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, ((the_gauge_principle_forced g L L').1).mpr hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, (((the_gauge_principle_forced g L L').1).mp hg).symm⟩

end APFOne.GaugeForced
