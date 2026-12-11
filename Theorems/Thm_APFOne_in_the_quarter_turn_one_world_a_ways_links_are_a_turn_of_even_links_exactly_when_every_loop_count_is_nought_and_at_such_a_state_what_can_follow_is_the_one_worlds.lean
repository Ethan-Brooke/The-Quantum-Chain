/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_quarter_turn_one_world_a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought_and_at_such_a_state_what_can_follow_is_the_one_worlds
title: The ring in the quarter-turn one world, and the converse of the loop count. A way's links are a turn of even links exactly when every loop count is nought, and two ways of linking are one turn apart exactly when their loop counts agree; a state is reached from even links by turns exactly when every loop count of both ways is nought, and at such a state what can follow is the one world's; and with the square, the quarter-turn one world meets every declared form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 08:58 Pacific: "yes, do both". The note of pass 239. The
 ring of pass 225 (Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair and its theorems: an odd loop
 leaves no section, and with the strings held even the loop is held even). Pass 238's loop count and its
 theorems. Pass 237's theorems on what can follow after turns. Sib's turnLinks.
 Def_APFOne_ACountOfQuarterTurnsAddedAlongTheGridFromTheOrigin.
status: Every statement is about the SUPPLIED quarter-turn one world on the supplied grid of whole-number
 places. Nothing is derived from the inputs. The converse uses that the grid has no loop that is not made of
 squares; on a grid that closes on itself it would need the counts around the closed lines too.
statement: in words.
 1. Adding along a line from nought to nought gives nought.
 2. Adding one place further adds the value there.
 3. Two counts along a line that agree at nought and step alike agree everywhere.
 4. Two lines whose values differ by the steps of a third count add to counts that differ by that count's
    change from nought.
 5. Where every loop count of a way's links is nought, the count added from the origin steps by the link
    along every axis at every place.
 6. A way's links are the links of even links turned place by place exactly when every loop count of them
    is nought.
 7. Two ways of linking are one turn apart exactly when every loop count of the one is that of the other.
 8. Two turns at each pair of places are one turn by their sum.
 9. Every state whose loop counts are all nought, for both ways, is reached from a state of the one world
    at even links by a list of turns.
 10. A state with some loop count not nought is reached from no state at even links by any list of turns.
 11. So a state is reached from even links by turns exactly when every loop count of both ways is nought.
 12. Where every loop count of both ways is nought, what can follow is what can follow a state of the one
     world.
 13. The quarter-turn one world meets every declared form in every context, a turn carries every word, at
     even links it is the one world; after any turns at the occupant no assignment of the nine readings fits
     every family read from its tie; and a state is reached from even links by turns exactly when every loop
     count is nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim of entanglement. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_ACountOfQuarterTurnsAddedAlongTheGridFromTheOrigin
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_no_turn_changes_a_loop_count_and_a_loop_of_any_count_but_nought_is_seen_by_what_can_follow
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_every_turn_at_the_occupant_is_a_quarter_turn_of_its_tie_so_every_line_of_the_square_keeps_its_count_and_no_assignment_fits_every_family
import Theorems.Thm_APFOne_the_quarter_turn_one_world_meets_every_declared_form_in_every_context_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation APFSib.Links

namespace APFOne.Quarter

/-- 1. Adding along a line from nought to nought gives nought. -/
theorem lineSum_zero (f : ℤ → ZMod 4) : lineSum f 0 = 0 := by simp [lineSum]

/-- 2. Adding one place further adds the value there. -/
theorem lineSum_succ (f : ℤ → ZMod 4) (n : ℤ) : lineSum f (n + 1) = lineSum f n + f n := by
  by_cases h : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have e2 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have e3 : (m : ℤ).toNat = m := by omega
    have e4 : (-(m : ℤ)).toNat = 0 := by omega
    simp only [lineSum, e1, e2, e3, e4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    subst hm
    have e1 : (-(m : ℤ) - 1 + 1).toNat = 0 := by omega
    have e2 : (-(-(m : ℤ) - 1 + 1)).toNat = m := by omega
    have e3 : (-(m : ℤ) - 1).toNat = 0 := by omega
    have e4 : (-(-(m : ℤ) - 1)).toNat = m + 1 := by omega
    simp only [lineSum, e1, e2, e3, e4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring

/-- 3. Two counts along a line that agree at nought and step alike agree everywhere. -/
theorem counts_that_agree_at_nought_and_step_alike_agree (a b : ℤ → ZMod 4) (h0 : a 0 = b 0)
    (hs : ∀ n, a (n + 1) - a n = b (n + 1) - b n) : ∀ n, a n = b n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih =>
    have := hs i
    rw [ih] at this
    exact sub_left_inj.mp this
  | pred i ih =>
    have := hs (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ih] at this
    exact sub_right_inj.mp this

/-- 4. Lines whose values differ by the steps of a count add to sums that differ by its change from
nought. -/
theorem lineSum_sub_of_steps (f h F : ℤ → ZMod 4) (hd : ∀ k, f k - h k = F (k + 1) - F k) (n : ℤ) :
    lineSum f n - lineSum h n = F n - F 0 := by
  refine counts_that_agree_at_nought_and_step_alike_agree (fun n => lineSum f n - lineSum h n)
    (fun n => F n - F 0) ?_ ?_ n
  · simp [lineSum_zero]
  · intro m
    show lineSum f (m + 1) - lineSum h (m + 1) - (lineSum f m - lineSum h m) = F (m + 1) - F 0 - (F m - F 0)
    simp only [lineSum_succ]
    calc lineSum f m + f m - (lineSum h m + h m) - (lineSum f m - lineSum h m) = f m - h m := by ring
      _ = F (m + 1) - F m := hd m
      _ = F (m + 1) - F 0 - (F m - F 0) := by ring

/-- 5. Where every loop count is nought, the count added from the origin steps by the link along every
axis at every place. -/
theorem where_every_loop_count_is_nought_the_count_from_the_origin_steps_by_the_link (L : LinksQ)
    (hL : ∀ k k' q, loopCount L k k' q = 0) (k : Fin 3) (p : V3) :
    potential L (APFPaper6.MarkGrid.ahead k p) - potential L p = L k p := by
  obtain ⟨x, y, z⟩ := p
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl
  · show lineSum (fun i => L 0 ⟨i, 0, 0⟩) (x + 1) + lineSum (fun j => L 1 ⟨x + 1, j, 0⟩) y +
        lineSum (fun k => L 2 ⟨x + 1, y, k⟩) z - (lineSum (fun i => L 0 ⟨i, 0, 0⟩) x +
        lineSum (fun j => L 1 ⟨x, j, 0⟩) y + lineSum (fun k => L 2 ⟨x, y, k⟩) z) = L 0 ⟨x, y, z⟩
    have h1 := lineSum_sub_of_steps (fun j => L 1 ⟨x + 1, j, 0⟩) (fun j => L 1 ⟨x, j, 0⟩)
      (fun j => L 0 ⟨x, j, 0⟩)
      (fun j => by
        have h := hL 0 1 ⟨x, j, 0⟩
        change L 0 ⟨x, j, 0⟩ + L 1 ⟨x + 1, j, 0⟩ - L 0 ⟨x, j + 1, 0⟩ - L 1 ⟨x, j, 0⟩ = 0 at h
        linear_combination h) y
    have h2 := lineSum_sub_of_steps (fun k => L 2 ⟨x + 1, y, k⟩) (fun k => L 2 ⟨x, y, k⟩)
      (fun k => L 0 ⟨x, y, k⟩)
      (fun k => by
        have h := hL 0 2 ⟨x, y, k⟩
        change L 0 ⟨x, y, k⟩ + L 2 ⟨x + 1, y, k⟩ - L 0 ⟨x, y, k + 1⟩ - L 2 ⟨x, y, k⟩ = 0 at h
        linear_combination h) z
    rw [lineSum_succ]
    linear_combination h1 + h2
  · show lineSum (fun i => L 0 ⟨i, 0, 0⟩) x + lineSum (fun j => L 1 ⟨x, j, 0⟩) (y + 1) +
        lineSum (fun k => L 2 ⟨x, y + 1, k⟩) z - (lineSum (fun i => L 0 ⟨i, 0, 0⟩) x +
        lineSum (fun j => L 1 ⟨x, j, 0⟩) y + lineSum (fun k => L 2 ⟨x, y, k⟩) z) = L 1 ⟨x, y, z⟩
    have h2 := lineSum_sub_of_steps (fun k => L 2 ⟨x, y + 1, k⟩) (fun k => L 2 ⟨x, y, k⟩)
      (fun k => L 1 ⟨x, y, k⟩)
      (fun k => by
        have h := hL 2 1 ⟨x, y, k⟩
        change L 2 ⟨x, y, k⟩ + L 1 ⟨x, y, k + 1⟩ - L 2 ⟨x, y + 1, k⟩ - L 1 ⟨x, y, k⟩ = 0 at h
        linear_combination -h) z
    rw [lineSum_succ]
    linear_combination h2
  · show lineSum (fun i => L 0 ⟨i, 0, 0⟩) x + lineSum (fun j => L 1 ⟨x, j, 0⟩) y +
        lineSum (fun k => L 2 ⟨x, y, k⟩) (z + 1) - (lineSum (fun i => L 0 ⟨i, 0, 0⟩) x +
        lineSum (fun j => L 1 ⟨x, j, 0⟩) y + lineSum (fun k => L 2 ⟨x, y, k⟩) z) = L 2 ⟨x, y, z⟩
    rw [lineSum_succ]
    ring

/-- 6. A way's links are even links turned place by place exactly when every loop count is nought. -/
theorem a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought (L : LinksQ) :
    (∃ g : V3 → ZMod 4, turnLinksAll g (fun _ _ => 0) = L) ↔ ∀ k k' q, loopCount L k k' q = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ k k' q
    rw [a_loop_count_after_the_links_are_turned]
    simp [loopCount]
  · intro hL
    refine ⟨potential L, ?_⟩
    funext k p
    simp only [turnLinksAll, turnLinks, zero_add]
    exact where_every_loop_count_is_nought_the_count_from_the_origin_steps_by_the_link L hL k p

/-- 7. Two ways of linking are one turn apart exactly when their loop counts agree. -/
theorem two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree (L L' : LinksQ) :
    (∃ g : V3 → ZMod 4, turnLinksAll g L' = L) ↔ ∀ k k' q, loopCount L k k' q = loopCount L' k k' q := by
  constructor
  · rintro ⟨g, rfl⟩ k k' q
    exact a_loop_count_after_the_links_are_turned g L' k k' q
  · intro h
    obtain ⟨g, hg⟩ := (a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought
      (fun k p => L k p - L' k p)).2 (fun k k' q => by
        have := h k k' q
        simp only [loopCount] at this ⊢
        linear_combination this)
    refine ⟨g, ?_⟩
    funext k p
    have e := congrFun (congrFun hg k) p
    simp only [turnLinksAll, turnLinks, zero_add] at e ⊢
    linear_combination e

/-- 8. Two turns at each pair of places are one turn by their sum. -/
theorem turnJointAt_turnJointAt (n m : V3 → V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnJointAt n (turnJointAt m Ψ) = turnJointAt (fun p q => n p q + m p q) Ψ := by
  funext p q
  simp only [turnJointAt, jointPow, iPow_add]

/-- 9. Every state whose loop counts are all nought is reached from even links by a list of turns. -/
theorem every_state_whose_loop_counts_are_all_nought_is_reached_from_even_links_by_turns {c : APFOne.Ctx}
    (x : StQ c) (h : ∀ k k' q, loopCount x.1.2.1 k k' q = 0 ∧ loopCount x.1.2.2 k k' q = 0) :
    ∃ (y : APFOne.St c) (turns : List (Bool × (V3 → ZMod 4))),
      x = turns.foldr (fun wg z => gaugeQO wg.1 wg.2 z) (evenQO y) := by
  obtain ⟨g1, hg1⟩ := (a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought
    x.1.2.1).2 (fun k k' q => (h k k' q).1)
  obtain ⟨g2, hg2⟩ := (a_ways_links_are_a_turn_of_even_links_exactly_when_every_loop_count_is_nought
    x.1.2.2).2 (fun k k' q => (h k k' q).2)
  obtain ⟨⟨⟨rc, Ψ⟩, ⟨L1, L2⟩⟩, m⟩ := x
  refine ⟨((rc, turnJointAt (fun p q => -g1 p - g2 q) Ψ), m), [(true, g1), (false, g2)], ?_⟩
  have e1 := fun Φ => (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g1 Φ).1
  have e2 := fun Φ => (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g2 Φ).2
  simp only [List.foldr_cons, List.foldr_nil, gaugeQO, gaugeQ, evenQO, evenQ, turnWay, turnLinksOf]
  rw [e2, e1, turnJointAt_turnJointAt, turnJointAt_turnJointAt]
  simp only at hg1 hg2
  rw [hg1, hg2]
  have e0 : (turnJointAt (fun p q => g1 p + g2 q + (-g1 p - g2 q)) Ψ) = Ψ := by
    funext p q
    have : g1 p + g2 q + (-g1 p - g2 q) = 0 := by ring
    simp only [turnJointAt, this]
    rfl
  rw [e0]

/-- 10. A state with some loop count not nought is reached from no state at even links by turns. -/
theorem a_state_with_a_loop_count_not_nought_is_reached_from_no_state_at_even_links_by_turns
    {c : APFOne.Ctx} (x : StQ c) (k k' : Fin 3) (q : V3)
    (h : loopCount x.1.2.1 k k' q ≠ 0 ∨ loopCount x.1.2.2 k k' q ≠ 0) :
    ¬ ∃ (y : APFOne.St c) (turns : List (Bool × (V3 → ZMod 4))),
      x = turns.foldr (fun wg z => gaugeQO wg.1 wg.2 z) (evenQO y) := by
  rintro ⟨y, turns, rfl⟩
  have := after_any_turns_from_even_links_every_loop_count_is_nought y turns k k' q
  rcases h with h | h
  · exact h this.1
  · exact h this.2

/-- 11. A state is reached from even links by turns exactly when every loop count of both ways is
nought. -/
theorem a_state_is_reached_from_even_links_by_turns_exactly_when_every_loop_count_is_nought
    {c : APFOne.Ctx} (x : StQ c) :
    (∃ (y : APFOne.St c) (turns : List (Bool × (V3 → ZMod 4))),
      x = turns.foldr (fun wg z => gaugeQO wg.1 wg.2 z) (evenQO y)) ↔
      ∀ k k' q, loopCount x.1.2.1 k k' q = 0 ∧ loopCount x.1.2.2 k k' q = 0 := by
  constructor
  · rintro ⟨y, turns, rfl⟩ k k' q
    exact after_any_turns_from_even_links_every_loop_count_is_nought y turns k k' q
  · exact every_state_whose_loop_counts_are_all_nought_is_reached_from_even_links_by_turns x

/-- 12. Where every loop count is nought, what can follow is what can follow a state of the one world. -/
theorem where_every_loop_count_is_nought_what_can_follow_is_the_one_worlds (C : NNReal) {c : APFOne.Ctx}
    (x : StQ c) (h : ∀ k k' q, loopCount x.1.2.1 k k' q = 0 ∧ loopCount x.1.2.2 k k' q = 0) :
    ∃ y : APFOne.St c, ∀ W : WordFrom APFOne.Fr c, InClassQO C c x W ↔ APFOne.InClass C c y W := by
  obtain ⟨y, turns, rfl⟩ := every_state_whose_loop_counts_are_all_nought_is_reached_from_even_links_by_turns x h
  exact ⟨y, fun W => after_any_turns_from_even_links_what_can_follow_is_the_one_worlds C c y turns W⟩

/-- 13. The quarter-turn one world meets every declared form; after any turns at the occupant no
assignment of the nine readings fits every family read from its tie; and a state is reached from even links
by turns exactly when every loop count is nought. -/
theorem the_quarter_turn_one_world_meets_every_declared_form_its_square_holds_after_any_turns_and_a_state_is_reached_from_even_links_exactly_when_every_loop_count_is_nought
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    (SevenHoldQ C (each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := APFOne.Ctx) (D := DistQ) (P := APFOne.Pr) (R := APFOne.Res)
        (Record := APFOne.Rec) APFOne.wholeRes APFOne.calibration APFOne.maint suffQ usesQ
        (fun _ _ => True) (fun g => ((APFOne.cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
      (∀ (w : Bool) (n : V3 → ZMod 4) (g : APFOne.Ctx) (x : StQ g) (W : WordFrom APFOne.Fr g),
        InClassQO C g (gaugeQO w n x) W ↔ InClassQO C g x W) ∧
      (∀ (g : APFOne.Ctx) (x : APFOne.St g) (W : WordFrom APFOne.Fr g),
        InClassQO C g (evenQO x) W ↔ APFOne.InClass C g x W)) ∧
    (∀ (c : APFOne.Ctx) (turns : List (Bool × (V3 → ZMod 4))),
      ¬ ∃ x : APFB06.ByTheTie.Square.SqS, ∀ (isRow : Bool) (k : Fin 3),
        APFOne.TheSquare.foundOnLine isRow k
          ((turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO (APFOne.occAt p0 c))).1.1.2 p0 p0)
          (fun i => x (APFOne.TheSquare.lineCell isRow k i))) ∧
    (∀ (c : APFOne.Ctx) (x : StQ c),
      (∃ (y : APFOne.St c) (turns : List (Bool × (V3 → ZMod 4))),
        x = turns.foldr (fun wg z => gaugeQO wg.1 wg.2 z) (evenQO y)) ↔
        ∀ k k' q, loopCount x.1.2.1 k k' q = 0 ∧ loopCount x.1.2.2 k k' q = 0) :=
  ⟨the_quarter_turn_one_world_meets_every_declared_form_a_turn_carries_every_word_and_at_even_links_it_is_the_one_world
      C hC p0,
    fun c turns =>
      after_any_turns_at_the_occupant_no_assignment_of_the_nine_readings_fits_every_family_read_from_its_tie
        p0 c turns,
    fun _ x => a_state_is_reached_from_even_links_by_turns_exactly_when_every_loop_count_is_nought x⟩

end APFOne.Quarter
