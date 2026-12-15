/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_hand_is_the_arrows_chirality_the_world_run_backward_seen_through_a_half_turn_is_the_world_of_the_other_hand_in_the_grids_own_order
title: The hand is the arrow's chirality: the world run backward, seen through a half turn, is the world of the
 other hand in the grid's own order
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 15:35 Pacific (see the definition file). Builds on B32 (row 1587, imported),
 P (record 209, rows 1581 and 1582) and this packet's undoing theorems (Part 1).
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. The mirror coin of row 1587 is the walk back's coin (Part 6). A half turn of space takes each
 place p to (-p.z, -p.y, -p.x): two reflections, so a turn and not a reflection.
 1. The grid's tick through links is the tick with the relay for its coin, and its run the run with the relay.
 2. The half turn is the first and third axes exchanged, then every axis turned back; done twice it is nothing.
 3. A step walked back along an axis, seen through the half turn, is a step forward along the exchanged axis,
    through the links read through the half turn. So the grid's round walked back, seen through the half turn, is
    the round in the grid's own order 0 1 2 with the mirror coin, through those links, read in at each place by the
    relay and out by the mirror coin (twice the walk back). The same holds of every number n of rounds, with the
    reading only at the two ends.
 4. Reversing the round's order is reversing the hand: the relay's round in the order 2 1 0, read through Part 1's
    frame and seen through the half turn, is the mirror coin's round in the grid's order. No time is reversed in
    this one, and space is only turned.
 5. The relay meets P with the hand as named, not reversed. The mirror coin meets P with the hand reversed (row
    1587, items 2 and 3), not as named (item 4).
 6. Together: the world run forward has the hand as named; the same world run backward, every round, seen through a
    turn of space and read only at its ends, is a world of the same form, in the grid's own order, with the hand
    reversed.
note: What it shows. B32 left the hand (which unit names the next axis) as a convention, or a chirality to be ruled
 or derived from elsewhere. It is the arrow's chirality: undoing a round reverses its order (Part 1), reversing the
 order is reversing the hand (4), and the world run backward is the world of the other hand (3, 6), with space
 turned, not reflected. So the two hands are the world's two directions of time, with space's orientation held:
 the hand is fixed once the arrow is, and the arrow once the hand is. This is the bookmark of 9 December (the hand
 and the arrow fixed together) found in the grid itself. What it does not show: which arrow (not derived; the
 author's line of 13 December, under record 200, has it fixed at the big bang); that every reading of the walk back
 agrees (Part 1 reads it as the relay in the order 2 1 0 with space unturned; bringing that order back needs an
 exchange of two axes, a reflection, so the pairing there is with space reflected, which agrees with this one if the
 hand is read against space's orientation as well; that agreement for every reading is not typed); anything about
 makings or the occupant. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHandAndTheArrowATickWithAnyCoinARunOfThemAHalfTurnOfSpaceLinksReadThroughItAndPremisePWithEitherHand
import Theorems.Thm_APFSib_other_reflections_only_an_exchange_of_two_axes_restores_the_rounds_order_turning_some_axes_back_carries_no_tick_and_no_exchange_keeps_a_nudge
import Theorems.Thm_APFOne_the_hand_is_the_ticks_chirality_the_mirror_coin_meets_P_with_the_hand_reversed_and_neither_the_order_of_the_outputs_nor_three_ticks_phase_tells_the_two_apart

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.TickRule

/-! ### 1. Ticks with any coin -/

/-- The grid's tick through links is the tick with the relay for its coin. -/
theorem the_grids_tick_is_the_tick_with_the_relay (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk ψ = tickCoin relay k lnk ψ := rfl

/-- So the grid's run of ticks is the run with the relay for its coin. -/
theorem the_grids_run_is_the_run_with_the_relay (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4), runTicks L ks ψ = runCoin relay L ks ψ := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih => intro ψ; exact ih _

/-- A tick with a coin is the tick with no coin of the field the coin has made. -/
theorem a_tick_with_a_coin_is_the_step_of_the_coins_field (c : Num4 → Num4) (k : Fin 3) (lnk : V3 → ZMod 4)
    (ψ : V3 → Num4) : tickCoin c k lnk ψ = tickCoin (fun q => q) k lnk (atEach c ψ) := rfl

/-! ### 2. The half turn -/

/-- The half turn is two reflections: the first and third axes exchanged, then every axis turned back. So it is
a turn of space, not a reflection. Done twice it is nothing. -/
theorem the_half_turn_is_two_reflections (p : V3) :
    halfTurn p = reflect (fun _ => true) (swapV02 p) ∧ halfTurn (halfTurn p) = p := by
  refine ⟨?_, ?_⟩
  · simp [halfTurn, reflect, swapV02]
  · simp [halfTurn]

theorem halfTurn_behind (k : Fin 3) (p : V3) : halfTurn (behind k p) = ahead (swapAxis02 k) (halfTurn p) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · show halfTurn (behind 0 p) = ahead 2 (halfTurn p)
    ext <;> simp [halfTurn, behind, ahead]
    ring
  · show halfTurn (behind 1 p) = ahead 1 (halfTurn p)
    ext <;> simp [halfTurn, behind, ahead]
    ring
  · show halfTurn (behind 2 p) = ahead 0 (halfTurn p)
    ext <;> simp [halfTurn, behind, ahead]
    ring
  · omega

theorem halfTurn_ahead (k : Fin 3) (p : V3) : halfTurn (ahead k p) = behind (swapAxis02 k) (halfTurn p) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · show halfTurn (ahead 0 p) = behind 2 (halfTurn p)
    ext <;> simp [halfTurn, behind, ahead]
    ring
  · show halfTurn (ahead 1 p) = behind 1 (halfTurn p)
    ext <;> simp [halfTurn, behind, ahead]
    ring
  · show halfTurn (ahead 2 p) = behind 0 (halfTurn p)
    ext <;> simp [halfTurn, behind, ahead]
    ring
  · omega

/-! ### 3. The walk back, seen through the half turn -/

/-- A step walked back along the exchanged axis, seen through the half turn, is a step forward along the axis,
through the links read through the half turn. -/
theorem a_step_walked_back_seen_through_the_half_turn_is_a_step_forward (L : Fin 3 → V3 → ZMod 4) (k : Fin 3)
    (φ : V3 → Num4) :
    (fun p => stepBack (swapAxis02 k) (L (swapAxis02 k)) φ (halfTurn p)) =
      tickCoin (fun q => q) k (halfTurnLinks L k) (fun p => φ (halfTurn p)) := by
  funext p
  simp only [stepBack, tickCoin, halfTurnLinks, halfTurn_behind, halfTurn_ahead, behind_ahead, neg_neg]

theorem relayBack_relay (q : Num4) : relayBack (relay q) = twice q := by
  ext <;> simp [relayBack, relay, twice] <;> ring

theorem relayBack_twice (q : Num4) : relayBack (twice q) = twice (relayBack q) := by
  ext <;> simp [relayBack, twice] <;> ring

theorem step_twice (k : Fin 3) (lnk : V3 → ZMod 4) (χ : V3 → Num4) :
    tickCoin (fun q => q) k lnk (atEach twice χ) = atEach twice (tickCoin (fun q => q) k lnk χ) := by
  funext p
  simp only [tickCoin, atEach]
  rw [← iPow_comm twice twice_iTurn, ← iPow_comm twice twice_iTurn, twice_trueFrom]

/-- The grid's round walked back, seen through the half turn, is the round in the grid's own order 0 1 2 with
the mirror coin, through the links read through the half turn: read in by the relay and out by the mirror coin,
it is twice the walk back. -/
theorem the_round_walked_back_seen_through_the_half_turn_is_a_round_of_the_mirror_coin_once
    (L : Fin 3 → V3 → ZMod 4) (ψ : V3 → Num4) :
    atEach twice (fun p => walkBack L roundList ψ (halfTurn p)) =
      atEach relayBack (runCoin relayBack (halfTurnLinks L) roundList (atEach relay (fun p => ψ (halfTurn p)))) := by
  have hs := a_step_walked_back_seen_through_the_half_turn_is_a_step_forward L
  have e0 : ∀ φ : V3 → Num4, (fun p => tickBack 0 (L 0) φ (halfTurn p)) =
      atEach relayBack (tickCoin (fun q => q) 2 (halfTurnLinks L 2) (fun p => φ (halfTurn p))) := by
    intro φ; rw [← hs 2]; rfl
  have e1 : ∀ φ : V3 → Num4, (fun p => tickBack 1 (L 1) φ (halfTurn p)) =
      atEach relayBack (tickCoin (fun q => q) 1 (halfTurnLinks L 1) (fun p => φ (halfTurn p))) := by
    intro φ; rw [← hs 1]; rfl
  have e2 : ∀ φ : V3 → Num4, (fun p => tickBack 2 (L 2) φ (halfTurn p)) =
      atEach relayBack (tickCoin (fun q => q) 0 (halfTurnLinks L 0) (fun p => φ (halfTurn p))) := by
    intro φ; rw [← hs 0]; rfl
  have hW : (fun p => walkBack L roundList ψ (halfTurn p)) =
      fun p => tickBack 0 (L 0) (tickBack 1 (L 1) (tickBack 2 (L 2) ψ)) (halfTurn p) := rfl
  have hR : runCoin relayBack (halfTurnLinks L) roundList (atEach relay (fun p => ψ (halfTurn p))) =
      tickCoin (fun q => q) 2 (halfTurnLinks L 2) (atEach relayBack
        (tickCoin (fun q => q) 1 (halfTurnLinks L 1) (atEach relayBack
          (tickCoin (fun q => q) 0 (halfTurnLinks L 0)
            (atEach relayBack (atEach relay (fun p => ψ (halfTurn p)))))))) := rfl
  have hRR : atEach relayBack (atEach relay (fun p => ψ (halfTurn p))) = atEach twice (fun p => ψ (halfTurn p)) := by
    funext p; simp only [atEach]; exact relayBack_relay _
  have hT : ∀ χ : V3 → Num4, atEach relayBack (atEach twice χ) = atEach twice (atEach relayBack χ) := by
    intro χ; funext p; simp only [atEach]; exact relayBack_twice _
  rw [hW, e0, e1, e2, hR, hRR, step_twice, hT, step_twice, hT, step_twice, hT]

theorem relay_relayBack (q : Num4) : relay (relayBack q) = twice q := by
  ext <;> simp [relayBack, relay, twice] <;> ring

theorem tickCoin_relayBack_twice (k : Fin 3) (lnk : V3 → ZMod 4) (χ : V3 → Num4) :
    tickCoin relayBack k lnk (atEach twice χ) = atEach twice (tickCoin relayBack k lnk χ) := by
  funext p
  simp only [tickCoin, atEach]
  rw [relayBack_twice, relayBack_twice, ← iPow_comm twice twice_iTurn, ← iPow_comm twice twice_iTurn,
    twice_trueFrom]

theorem runCoin_relayBack_twice (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (χ : V3 → Num4),
      runCoin relayBack L ks (atEach twice χ) = atEach twice (runCoin relayBack L ks χ) := by
  intro ks
  induction ks with
  | nil => intro χ; rfl
  | cons k ks ih => intro χ; simp only [runCoin]; rw [tickCoin_relayBack_twice, ih]

theorem iterate_runCoin_twice (L : Fin 3 → V3 → ZMod 4) (n : ℕ) :
    ∀ χ : V3 → Num4, (runCoin relayBack L roundList)^[n] (atEach twice χ) =
      atEach twice ((runCoin relayBack L roundList)^[n] χ) := by
  induction n with
  | zero => intro χ; rfl
  | succ n ih =>
    intro χ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, runCoin_relayBack_twice, ih]

/-- So the whole history walked back, n rounds, seen through the half turn, is n rounds forward in the grid's
order with the mirror coin, read in by the relay and out by the mirror coin only at its two ends. -/
theorem every_round_walked_back_seen_through_the_half_turn_is_a_round_of_the_mirror_coin
    (L : Fin 3 → V3 → ZMod 4) (n : ℕ) :
    ∀ ψ : V3 → Num4, atEach twice (fun p => walkBackRounds L n ψ (halfTurn p)) =
      atEach relayBack ((runCoin relayBack (halfTurnLinks L) roundList)^[n]
        (atEach relay (fun p => ψ (halfTurn p)))) := by
  induction n with
  | zero =>
    intro ψ; funext p; simp only [atEach]
    show twice (ψ (halfTurn p)) = relayBack (relay (ψ (halfTurn p)))
    rw [relayBack_relay]
  | succ n ih =>
    intro ψ
    set R := runCoin relayBack (halfTurnLinks L) roundList with hRdef
    have one := the_round_walked_back_seen_through_the_half_turn_is_a_round_of_the_mirror_coin_once L ψ
    have hw : walkBackRounds L (n + 1) ψ = walkBackRounds L n (walkBack L roundList ψ) :=
      Function.iterate_succ_apply _ _ _
    have key : atEach twice (atEach twice (fun p => walkBackRounds L (n + 1) ψ (halfTurn p))) =
        atEach twice (atEach relayBack (R^[n + 1] (atEach relay (fun p => ψ (halfTurn p))))) := by
      rw [hw]
      have ih' := ih (walkBack L roundList ψ)
      calc atEach twice (atEach twice (fun p => walkBackRounds L n (walkBack L roundList ψ) (halfTurn p)))
          = atEach twice (atEach relayBack (R^[n] (atEach relay (fun p => walkBack L roundList ψ (halfTurn p))))) := by
            rw [ih']
        _ = atEach relayBack (R^[n] (atEach relay (atEach twice (fun p => walkBack L roundList ψ (halfTurn p))))) := by
            have a1 : ∀ χ : V3 → Num4, atEach relay (atEach twice χ) = atEach twice (atEach relay χ) := by
              intro χ; funext p; simp only [atEach]; exact relay_twice _
            rw [a1, iterate_runCoin_twice]
            funext p; simp only [atEach]; exact (relayBack_twice _).symm
        _ = atEach relayBack (R^[n] (atEach relay (atEach relayBack (R (atEach relay (fun p => ψ (halfTurn p))))))) := by
            rw [one]
        _ = atEach twice (atEach relayBack (R^[n + 1] (atEach relay (fun p => ψ (halfTurn p))))) := by
            have a2 : ∀ χ : V3 → Num4, atEach relay (atEach relayBack χ) = atEach twice χ := by
              intro χ; funext p; simp only [atEach]; exact relay_relayBack _
            rw [a2, iterate_runCoin_twice, Function.iterate_succ_apply]
            funext p; simp only [atEach]; exact relayBack_twice _
    funext p
    exact twice_injective (congrFun key p)

/-- Reversing the round's order is reversing the hand. The relay's round with its axes in the reversed order
2 1 0, read through the frame (Part 1) and seen through the half turn, is the mirror coin's round in the grid's own
order. No time is reversed here, and space is only turned. -/
theorem reversing_the_rounds_order_is_reversing_the_hand (L : Fin 3 → V3 → ZMod 4) (ψ : V3 → Num4) :
    atEach twice (fun p => atEach (iTurn^[3]) (atEach frame (atEach relay (runTicks L [2, 1, 0] ψ))) (halfTurn p)) =
      atEach relayBack (runCoin relayBack (halfTurnLinks L) roundList
        (atEach relay (fun p => atEach frame (atEach relay ψ) (halfTurn p)))) := by
  have h := the_round_walked_back_seen_through_the_half_turn_is_a_round_of_the_mirror_coin_once L
    (atEach frame (atEach relay ψ))
  rw [undoing_a_run_reverses_its_axes_through_the_same_links] at h
  exact h

/-! ### 4. Premise P with each hand -/

/-- The relay meets P with the hand as named (rows 1581, 1582). -/
theorem the_relay_meets_P_with_the_hand_as_named : PNamed relay := by
  refine ⟨fun q => ?_, fun q => ?_⟩ <;> ext <;> simp [relay, farTurn, qmul, unitI, unitJ, unitK] <;> ring

/-- The relay does not meet P with the hand reversed. -/
theorem the_relay_does_not_meet_P_with_the_hand_reversed : ¬ PReversed relay := by
  intro h
  have := congrArg Num4.r (h.1 ⟨1, 0, 0, 0⟩)
  simp [relay, farTurn, qmul, unitI, unitK] at this

/-- The mirror coin, the walk back's coin, meets P with the hand reversed: row 1587's items 2 and 3. -/
theorem the_walk_backs_coin_meets_P_with_the_hand_reversed : PReversed relayBack :=
  ⟨fun q => (APFOne.TheHand.the_mirror_coin_lays_the_number_along_the_axis_named_third q).1,
    fun q => APFOne.TheHand.the_mirror_coin_meets_P_with_the_hand_reversed_at_two_ticks q⟩

/-- The mirror coin does not meet P with the hand as named: row 1587's item 4. -/
theorem the_walk_backs_coin_does_not_meet_P_with_the_hand_as_named : ¬ PNamed relayBack := fun h =>
  APFOne.TheHand.the_mirror_coin_does_not_meet_P_with_the_hand_as_named h.1

/-! ### 5. The hand is the arrow's -/

/-- The hand is the arrow's chirality. The grid's round, run forward, has the coin that meets P with the hand as
named and not reversed. The same world run backward, every round of it, seen through a half turn of space (a turn,
not a reflection) and read in and out at each place only at the two ends, is a run of rounds in the grid's own
order whose coin meets P with the hand reversed and not as named. -/
theorem the_hand_is_the_arrows_chirality (L : Fin 3 → V3 → ZMod 4) :
    (∀ ψ, runTicks L roundList ψ = runCoin relay L roundList ψ) ∧ PNamed relay ∧ ¬ PReversed relay ∧
      (∀ (n : ℕ) (ψ : V3 → Num4), atEach twice (fun p => walkBackRounds L n ψ (halfTurn p)) =
        atEach relayBack ((runCoin relayBack (halfTurnLinks L) roundList)^[n]
          (atEach relay (fun p => ψ (halfTurn p))))) ∧
      PReversed relayBack ∧ ¬ PNamed relayBack :=
  ⟨the_grids_run_is_the_run_with_the_relay L roundList, the_relay_meets_P_with_the_hand_as_named,
    the_relay_does_not_meet_P_with_the_hand_reversed,
    fun n => every_round_walked_back_seen_through_the_half_turn_is_a_round_of_the_mirror_coin L n,
    the_walk_backs_coin_meets_P_with_the_hand_reversed, the_walk_backs_coin_does_not_meet_P_with_the_hand_as_named⟩

end APFSib.Undoing
