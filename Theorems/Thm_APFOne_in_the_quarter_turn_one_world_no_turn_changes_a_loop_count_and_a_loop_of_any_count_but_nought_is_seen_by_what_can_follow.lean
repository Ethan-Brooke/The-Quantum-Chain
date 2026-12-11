/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_quarter_turn_one_world_no_turn_changes_a_loop_count_and_a_loop_of_any_count_but_nought_is_seen_by_what_can_follow
title: The loop count. In the quarter-turn one world no turn changes the count of quarter turns around any square of places, so from even links every loop count stays nought; and a state that differs from an even-link state only by one link of any count but nought, so with a loop of that count, has a word that can follow it and cannot follow the even-link state
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 08:03 Pacific: "Proceed". The note of pass 237, section 2.
 Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces. Sib's tick through links. The witness was found by
 a search over small fields, links and words run outside Lean; only what is typed here is claimed.
status: Every statement is about the SUPPLIED quarter-turn one world. Nothing is derived from the inputs. The
 witness is one supplied state and one word. Not shown: that two states with every loop count the same are
 always one turn list apart.
statement: in words.
 1. Going one place along one axis and then another is going along the other and then the one.
 2. No turn changes a loop count: neither of the turned way's links, nor of the other way's.
 3. So after any list of turns from even links every loop count of each way is nought.
 4. The first way's tick leaves a column of the field nought where it was nought.
 5. At even links, five ticks of the first way leave nothing at the place one along the first axis; with
    the one link of any count but nought, the first way is there on the side with its axis.
 6. The loop at the origin across the second and first axes has the count of that link.
 7. The word of five ticks and a making keeps one record. So a state with that one link of any count but
    nought is reached from even links by no list of turns, and
    at any capacity of at least one the word of five ticks and a making can follow it and cannot follow the
    state at even links.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Quarter

/-- 1. Going along one axis and then another is going along the other and then the one. -/
theorem ahead_comm (k k' : Fin 3) (q : V3) :
    APFPaper6.MarkGrid.ahead k (APFPaper6.MarkGrid.ahead k' q) =
      APFPaper6.MarkGrid.ahead k' (APFPaper6.MarkGrid.ahead k q) := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;>
    rcases APFPaper6.MarkGrid.every_axis k' with rfl | rfl | rfl <;> rfl

/-- 2. No turn changes a loop count. -/
theorem a_loop_count_after_the_links_are_turned (g : V3 → ZMod 4) (L : LinksQ) (k k' : Fin 3) (q : V3) :
    loopCount (turnLinksAll g L) k k' q = loopCount L k k' q := by
  simp only [loopCount, turnLinksAll, APFSib.Links.turnLinks]
  rw [ahead_comm k' k q]
  ring

theorem no_turn_changes_a_loop_count (w : Bool) (g : V3 → ZMod 4) (x : SQ) (k k' : Fin 3) (q : V3) :
    loopCount (gaugeQ w g x).2.1 k k' q = loopCount x.2.1 k k' q ∧
      loopCount (gaugeQ w g x).2.2 k k' q = loopCount x.2.2 k k' q := by
  cases w
  · exact ⟨rfl, a_loop_count_after_the_links_are_turned g x.2.2 k k' q⟩
  · exact ⟨a_loop_count_after_the_links_are_turned g x.2.1 k k' q, rfl⟩

/-- 3. After any list of turns from even links every loop count of each way is nought. -/
theorem after_any_turns_from_even_links_every_loop_count_is_nought {c : APFOne.Ctx} (x : APFOne.St c)
    (turns : List (Bool × (V3 → ZMod 4))) (k k' : Fin 3) (q : V3) :
    loopCount (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO x)).1.2.1 k k' q = 0 ∧
      loopCount (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO x)).1.2.2 k k' q = 0 := by
  induction turns with
  | nil => exact ⟨by simp [loopCount, evenQO, evenQ], by simp [loopCount, evenQO, evenQ]⟩
  | cons wg turns ih =>
    rw [List.foldr_cons]
    obtain ⟨h1, h2⟩ := no_turn_changes_a_loop_count wg.1 wg.2
      (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO x)).1 k k' q
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

/-- 4. The first way's tick leaves a column of the field nought where it was nought. -/
theorem the_first_ways_tick_keeps_a_column_nought (k : Fin 3) (lnk : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) (h : ∀ p, Ψ p q = APFPaper6.TwoWaysGrid.zeroJ) (p : V3) :
    APFSib.Links.tickFirstThrough k lnk Ψ p q = APFPaper6.TwoWaysGrid.zeroJ := by
  have h1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext p'; rw [h]; rfl
  have h2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext p'; rw [h]; rfl
  show APFPaper6.TwoWaysGrid.swapJ
      (APFSib.Links.tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) p,
        APFSib.Links.tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) p) =
    APFPaper6.TwoWaysGrid.zeroJ
  rw [h1, h2]
  simp only [APFSib.Links.tickThrough]
  rw [show APFPaper6.MarkWorld.relay (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ from rfl,
    APFSib.Links.iPow_zero_num, APFSib.Links.iPow_zero_num]
  rfl

/-- 5. At even links five ticks leave nothing at the place one along the first axis. -/
theorem at_even_links_five_ticks_leave_nothing_there (q : V3) :
    (fiveTicks (fun _ _ => 0) witnessField ⟨1, 0, 0⟩ q).1 = ⟨0, 0, 0, 0⟩ := by
  by_cases hq : q = ⟨0, 0, 0⟩
  · subst hq; decide
  · have h0 : ∀ p, witnessField p q = APFPaper6.TwoWaysGrid.zeroJ := fun p => by
      simp [witnessField, hq]
    have h := the_first_ways_tick_keeps_a_column_nought
    have e : fiveTicks (fun _ _ => 0) witnessField ⟨1, 0, 0⟩ q = APFPaper6.TwoWaysGrid.zeroJ :=
      h 2 (fun _ => 0) _ q (h 1 (fun _ => 0) _ q (h 0 (fun _ => 0) _ q (h 2 (fun _ => 0) _ q
        (h 1 (fun _ => 0) _ q h0)))) ⟨1, 0, 0⟩
    rw [e]; rfl

/-- With the one link of any count but nought, the first way is there on the side with its axis. -/
theorem with_one_link_of_any_count_but_nought_five_ticks_leave_the_first_way_there (n : ZMod 4) (hn : n ≠ 0) :
    (fiveTicks (witnessLinks n) witnessField ⟨1, 0, 0⟩ ⟨0, 0, 0⟩).1 ≠ ⟨0, 0, 0, 0⟩ := by
  have : n = 1 ∨ n = 2 ∨ n = 3 := by revert n; decide
  rcases this with rfl | rfl | rfl <;> decide

/-- 6. The loop at the origin across the second and first axes has the count of that link. -/
theorem the_loop_at_the_origin_has_the_count_of_the_link (n : ZMod 4) :
    loopCount (witnessLinks n) 1 0 ⟨0, 0, 0⟩ = n := by
  revert n; decide

/-- 7. A state with that one link is reached from even links by no list of turns. -/
theorem a_state_with_one_link_of_any_count_but_nought_is_reached_from_even_links_by_no_turns
    {c : APFOne.Ctx} (x : APFOne.St c) (m : APFMark.Words.St c.2) (n : ZMod 4) (hn : n ≠ 0)
    (turns : List (Bool × (V3 → ZMod 4))) :
    turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO x) ≠ ((x.1, (witnessLinks n, fun _ _ => 0)), m) := by
  intro h
  have h1 := (after_any_turns_from_even_links_every_loop_count_is_nought x turns 1 0 ⟨0, 0, 0⟩).1
  rw [h] at h1
  exact hn ((the_loop_at_the_origin_has_the_count_of_the_link n).symm.trans h1)

/-- The word of five ticks and a making keeps one record. -/
theorem the_witness_word_keeps_one_record (b : APFOne.MCtx) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag ((0, 0), b) (witnessWord b).2 =
      {Sum.inl (APFPaper6.TiedGrid.wayRec true ((0 : Fin 3) + 1 + 1 + 1 + 1 + 1, 0) ⟨1, 0, 0⟩ true)} := by
  show APFOne.keptFrag _ _ _ _ ∪ (APFOne.keptFrag _ _ _ _ ∪ (APFOne.keptFrag _ _ _ _ ∪ (APFOne.keptFrag _ _ _ _ ∪
    (APFOne.keptFrag _ _ _ _ ∪ (APFOne.keptFrag _ _ _ _ ∪ ∅))))) = _
  simp only [APFOne.keptFrag, APFPaper6.TiedGrid.kf, Finset.map_empty, Finset.map_singleton, Finset.empty_union,
    Finset.union_empty]
  rfl

/-- And the loop is seen by what can follow. -/
theorem a_loop_of_any_count_but_nought_is_seen_by_what_can_follow (C : NNReal) (hC : 1 ≤ C)
    (b : APFOne.MCtx) (m : APFMark.Words.St b) (n : ZMod 4) (hn : n ≠ 0) :
    InClassQO C ((0, 0), b) ((((fun _ => false), witnessField), (witnessLinks n, fun _ _ => 0)), m)
        (witnessWord b) ∧
      ¬ InClassQO C ((0, 0), b) ((((fun _ => false), witnessField), (fun _ _ => 0, fun _ _ => 0)), m)
        (witnessWord b) := by
  refine ⟨⟨⟨_, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _,
    ⟨trivial, rfl⟩, _, ⟨?_, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · show APFPaper6.TwoWaysGrid.openFirstAt ⟨1, 0, 0⟩ true _
    dsimp only [actQO, actQ]
    exact ⟨⟨0, 0, 0⟩, with_one_link_of_any_count_but_nought_five_ticks_leave_the_first_way_there n hn⟩
  · show (((keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag ((0, 0), b) (witnessWord b).2).card : ℕ) :
        NNReal) ≤ C + APFMark.Words.cap b
    rw [the_witness_word_keeps_one_record b, Finset.card_singleton, Nat.cast_one]
    exact le_trans hC (le_add_of_nonneg_right (by simp))
  · rintro ⟨⟨z, y1, ⟨-, rfl⟩, y2, ⟨-, rfl⟩, y3, ⟨-, rfl⟩, y4, ⟨-, rfl⟩, y5, ⟨-, rfl⟩, y6, ⟨⟨q, hq⟩, rfl⟩,
      -⟩, -⟩
    dsimp only [actQO, actQ] at hq
    exact hq (at_even_links_five_ticks_leave_nothing_there q)

end APFOne.Quarter
