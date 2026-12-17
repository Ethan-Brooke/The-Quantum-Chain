/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_undoing_a_tick_through_any_links_is_the_tick_through_the_same_links_in_one_frame_so_undoing_a_run_reverses_its_axes_and_turns_no_link_over
title: Undoing a tick through any links is the same tick through the same links, read in one frame; so undoing a
 run of ticks is the run with its axes in reverse order, and no link is turned over. Under the tube form, two
 axes exchanged and a turn at each place carry the reversed run to the grid's own order through the tube form
 turned over
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:05 Pacific, "dig in on the time reversal stuff... we have a reading of
 time that could help here". His reading of 2026-11-28 20:33 Pacific: "Time reversal is undoing whatever
 information just landed" (call 62 as corrected: the mirror is conjugation with every link turned over and
 keeps time running forward; time reversal is the undoing of a word). The mirror's own theorem is row 497
 (run_mirF). The turn at each place is the theorem the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place
 (Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_..., in the inventory).
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. Phi is the frame applied after the relay at every place. A run of ticks walked back is the
 ticks walked back, the last first.
 1. The relay's walk back after the relay is twice the number, and the relay after its walk back too.
 2. A step walked back after the step is the field as it was.
 3. Undoing a step touches no link: the step walked back is the step through the same links with the two parts
    exchanged before and after.
 4. A tick walked back after the tick is twice the field.
 5. Undoing a tick: the tick walked back, read in Phi, is the same tick through the same links, read in Phi,
    turned by the unit. The per-place fact: the relay's walk back after the frame is the unit after the frame
    after the relay.
 6. Undoing a run: a run of ticks walked back, read in Phi, is the run with its axes in reverse order through the
    same links, read in Phi, turned by the unit once for each tick.
 7. A run walked back after the run is the field doubled once for each tick.
 8. Phi taken twice is twice the number: the frame is its own undoing.
 9. These runs are the world's own runs of ticks (runW of Def_APFOne_AWaysCarryingThroughAnyLinks..., on a list
    of ticks).
 10. So under the tube form: undoing a run is the reversed run under the tube form. No link is turned over.
 11. Two axes exchanged: exchanging the first two axes carries a tick, and any run, to the tick (run) along the
     exchanged axes through the exchanged links.
 12. The tube form with its first two axes exchanged is the tube form turned over, up to the turn tubeTurn at
     each place.
 13. So exchanging the first two axes and turning each place carries any run through the tube form to the run
     through the tube form turned over along the exchanged axes.
 14. The grid's round: undoing the round along the axes 0, 1, 2 under the tube form, read in Phi after the
     exchange and the turn, is the run along 2, 0, 1 (the grid's own order, started at the third axis) through
     the tube form turned over, turned by the unit three times.
note: What it shows. Undoing, the author's time reversal, conjugates nothing and turns no link over: it only
 reverses the order of the ticks' axes, in a fixed frame. The tube form is untouched by it. What turns the tube
 form over is the mirror of row 497, which keeps time running forward. Where the order of the axes is fixed
 (the grid world: 0, 1, 2), getting back to that order needs the first two axes exchanged; under the tube form
 that exchange turns the links over (12), so the mirror is needed as well (row 497): undoing is then an
 antiunitary map, as Wigner's time reversal is. With no links the exchange turns nothing over (11), so undoing
 is a unitary map. Checked numerically beside this file on a torus of 32 by 32 by 4, to round-off; the
 composition with row 497 is not typed here. What it does not show: anything about makings (a record is not
 undone here); that the order of the axes is time; that the world has the mirror's symmetry. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_UndoingATickThroughLinksTheWalkBackAFrameAtEachPlaceAndTwoAxesExchanged
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-! ### Lemmas -/

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp [ahead, behind]
  · simp [ahead, behind]
  · simp [ahead, behind]
  · omega

theorem iPow_comm (f : Num4 → Num4) (hf : ∀ q, f (iTurn q) = iTurn (f q)) (n : ZMod 4) (q : Num4) :
    f (iPow n q) = iPow n (f q) := by
  unfold iPow
  exact (Function.Commute.iterate_right (show Function.Commute f iTurn from hf) n.val) q

theorem swapParts_iTurn (q : Num4) : swapParts (iTurn q) = iTurn (swapParts q) := by
  rw [iTurn_apply, iTurn_apply]; simp only [swapParts]

theorem halfFrame_iTurn (q : Num4) : halfFrame (iTurn q) = iTurn (halfFrame q) := by
  rw [iTurn_apply, iTurn_apply]; simp only [halfFrame]

theorem relayBack_iTurn (q : Num4) : relayBack (iTurn q) = iTurn (relayBack q) := by
  rw [iTurn_apply, iTurn_apply]; simp only [relayBack]; ext <;> simp <;> ring

theorem twice_iTurn (q : Num4) : twice (iTurn q) = iTurn (twice q) := by
  rw [iTurn_apply, iTurn_apply]; simp only [twice]; ext <;> simp

theorem iTurn_iTurn_comm (q : Num4) : iTurn (iTurn q) = iTurn (iTurn q) := rfl

theorem swapParts_frame (q : Num4) : swapParts (frame q) = halfFrame q := by
  simp only [swapParts, frame, halfFrame]

theorem swapParts_halfFrame (q : Num4) : swapParts (halfFrame q) = frame q := by
  simp only [swapParts, frame, halfFrame]

theorem halfFrame_trueFrom (a b : Num4) : halfFrame (trueFrom a b) = trueFrom (halfFrame a) (halfFrame b) := by
  simp only [halfFrame, trueFrom]

theorem twice_trueFrom (a b : Num4) : twice (trueFrom a b) = trueFrom (twice a) (twice b) := by
  simp only [twice, trueFrom]

theorem tickThrough_eq_step (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk ψ = stepThrough k lnk (atEach relay ψ) := rfl

/-! ### 1. The relay and its walk back -/

theorem the_relays_walk_back_after_the_relay_is_twice_the_number (q : Num4) :
    relayBack (relay q) = twice q ∧ relay (relayBack q) = twice q := by
  constructor <;> (simp only [relayBack, relay, twice]; ext <;> simp <;> ring)

/-! ### 2. and 3. The step, walked back -/

theorem a_step_walked_back_after_the_step_is_the_field (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    stepBack k lnk (stepThrough k lnk ψ) = ψ := by
  funext p
  simp only [stepBack, stepThrough]
  rw [behind_ahead, ahead_behind, iPow_trueFrom, iPow_trueFrom, ← iPow_add, ← iPow_add, ← iPow_add,
    ← iPow_add, neg_add_cancel, add_neg_cancel, iPow_zero]
  simp only [trueFrom]

theorem undoing_a_step_touches_no_link (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    stepBack k lnk ψ = atEach swapParts (stepThrough k lnk (atEach swapParts ψ)) := by
  funext p
  simp only [stepBack, stepThrough, atEach]
  rw [← iPow_comm swapParts swapParts_iTurn, ← iPow_comm swapParts swapParts_iTurn]
  simp only [swapParts, trueFrom]

/-! ### 4. and 5. A tick, walked back -/

theorem a_tick_walked_back_after_the_tick_is_twice_the_field (k : Fin 3) (lnk : V3 → ZMod 4)
    (ψ : V3 → Num4) : tickBack k lnk (tickThrough k lnk ψ) = atEach twice ψ := by
  unfold tickBack
  rw [tickThrough_eq_step, a_step_walked_back_after_the_step_is_the_field]
  funext p
  exact (the_relays_walk_back_after_the_relay_is_twice_the_number (ψ p)).1

theorem the_relays_walk_back_after_the_frame (q : Num4) : relayBack (frame q) = iTurn (frame (relay q)) := by
  rw [iTurn_apply]; simp only [relayBack, frame, relay]; ext <;> simp <;> ring

theorem the_step_commutes_with_the_half_frame (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    stepThrough k lnk (atEach halfFrame ψ) = atEach halfFrame (stepThrough k lnk ψ) := by
  funext p
  simp only [stepThrough, atEach]
  rw [← iPow_comm halfFrame halfFrame_iTurn, ← iPow_comm halfFrame halfFrame_iTurn, halfFrame_trueFrom]

theorem undoing_a_tick_is_the_same_tick_through_the_same_links_in_the_frame (k : Fin 3) (lnk : V3 → ZMod 4)
    (ψ : V3 → Num4) :
    tickBack k lnk (atEach frame (atEach relay ψ)) =
      atEach iTurn (atEach frame (atEach relay (tickThrough k lnk ψ))) := by
  unfold tickBack
  rw [undoing_a_step_touches_no_link]
  have h : atEach swapParts (atEach frame (atEach relay ψ)) = atEach halfFrame (atEach relay ψ) := by
    funext p; simp only [atEach, swapParts_frame]
  rw [h, the_step_commutes_with_the_half_frame, ← tickThrough_eq_step]
  funext p
  simp only [atEach]
  rw [swapParts_halfFrame, the_relays_walk_back_after_the_frame]

/-! ### 6. and 7. A run, walked back -/

theorem tickBack_iTurn (k : Fin 3) (lnk : V3 → ZMod 4) (φ : V3 → Num4) :
    tickBack k lnk (atEach iTurn φ) = atEach iTurn (tickBack k lnk φ) := by
  funext p
  simp only [tickBack, stepBack, atEach]
  rw [← iPow_comm iTurn iTurn_iTurn_comm, ← iPow_comm iTurn iTurn_iTurn_comm, ← iTurn_trueFrom,
    relayBack_iTurn]

theorem tickBack_iterate (k : Fin 3) (lnk : V3 → ZMod 4) (m : ℕ) : ∀ φ : V3 → Num4,
    tickBack k lnk (atEach (iTurn^[m]) φ) = atEach (iTurn^[m]) (tickBack k lnk φ) := by
  induction m with
  | zero => intro φ; rfl
  | succ m ih =>
    intro φ
    have e : ∀ ψ : V3 → Num4, atEach (iTurn^[m + 1]) ψ = atEach (iTurn^[m]) (atEach iTurn ψ) := by
      intro ψ; funext p; simp only [atEach, Function.iterate_succ_apply]
    rw [e, ih, tickBack_iTurn, e]

theorem tickBack_twice (k : Fin 3) (lnk : V3 → ZMod 4) (φ : V3 → Num4) :
    tickBack k lnk (atEach twice φ) = atEach twice (tickBack k lnk φ) := by
  funext p
  simp only [tickBack, stepBack, atEach]
  rw [← iPow_comm twice twice_iTurn, ← iPow_comm twice twice_iTurn, ← twice_trueFrom]
  simp only [relayBack, twice, trueFrom]; ext <;> simp <;> ring

theorem tickBack_twice_iterate (k : Fin 3) (lnk : V3 → ZMod 4) (m : ℕ) : ∀ φ : V3 → Num4,
    tickBack k lnk (atEach (twice^[m]) φ) = atEach (twice^[m]) (tickBack k lnk φ) := by
  induction m with
  | zero => intro φ; rfl
  | succ m ih =>
    intro φ
    have e : ∀ ψ : V3 → Num4, atEach (twice^[m + 1]) ψ = atEach (twice^[m]) (atEach twice ψ) := by
      intro ψ; funext p; simp only [atEach, Function.iterate_succ_apply]
    rw [e, ih, tickBack_twice, e]

theorem runTicks_append (L : Fin 3 → V3 → ZMod 4) : ∀ (a b : List (Fin 3)) (ψ : V3 → Num4),
    runTicks L (a ++ b) ψ = runTicks L b (runTicks L a ψ) := by
  intro a
  induction a with
  | nil => intro b ψ; rfl
  | cons k a ih => intro b ψ; exact ih b _

theorem undoing_a_run_reverses_its_axes_through_the_same_links (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4),
      walkBack L ks (atEach frame (atEach relay ψ)) =
        atEach (iTurn^[ks.length]) (atEach frame (atEach relay (runTicks L ks.reverse ψ))) := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih =>
    intro ψ
    simp only [walkBack]
    rw [ih, tickBack_iterate, undoing_a_tick_is_the_same_tick_through_the_same_links_in_the_frame,
      List.reverse_cons, runTicks_append]
    funext p
    simp only [atEach, runTicks, List.length_cons, Function.iterate_succ_apply]

theorem a_run_walked_back_after_the_run_is_the_field_doubled (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4), walkBack L ks (runTicks L ks ψ) = atEach (twice^[ks.length]) ψ := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih =>
    intro ψ
    simp only [walkBack, runTicks]
    rw [ih, tickBack_twice_iterate, a_tick_walked_back_after_the_tick_is_twice_the_field]
    funext p
    simp only [atEach, List.length_cons, Function.iterate_succ_apply]

/-! ### 8. The frame is its own undoing -/

theorem the_frame_taken_twice_is_twice_the_number (q : Num4) : frame (relay (frame (relay q))) = twice q := by
  simp only [frame, relay, twice]; ext <;> simp <;> ring

/-! ### 9. and 10. The world's own runs, and the tube form -/

theorem runTicks_is_the_worlds_run (L : Fin 3 → V3 → ZMod 4) : ∀ (ks : List (Fin 3)) (ψ : V3 → Num4),
    runTicks L ks ψ = APFOne.AWaysCarrying.runW L (ks.map APFOne.AWaysCarrying.WorldStep.tick) ψ := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih => intro ψ; exact ih _

theorem under_the_tube_form_undoing_a_run_is_the_reversed_run_under_the_tube_form
    (ks : List (Fin 3)) (ψ : V3 → Num4) :
    walkBack APFOne.TubeForm.tubeFormLinks ks (atEach frame (atEach relay ψ)) =
      atEach (iTurn^[ks.length])
        (atEach frame (atEach relay (runTicks APFOne.TubeForm.tubeFormLinks ks.reverse ψ))) :=
  undoing_a_run_reverses_its_axes_through_the_same_links _ ks ψ

/-! ### 11. Two axes exchanged -/

theorem swapAxis_swapAxis (k : Fin 3) : swapAxis (swapAxis k) = k := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem swapV_swapV (p : V3) : swapV (swapV p) = p := rfl

theorem behind_swapV (k : Fin 3) (p : V3) : behind k (swapV p) = swapV (behind (swapAxis k) p) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem ahead_swapV (k : Fin 3) (p : V3) : ahead k (swapV p) = swapV (ahead (swapAxis k) p) := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem exchanging_two_axes_carries_a_tick (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (ψ : V3 → Num4) :
    swapF (tickThrough k (L k) ψ) = tickThrough (swapAxis k) (swapL L (swapAxis k)) (swapF ψ) := by
  funext p
  simp only [swapF, tickThrough, swapL, swapAxis_swapAxis]
  rw [behind_swapV, ahead_swapV]

theorem exchanging_two_axes_carries_a_run (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4),
      swapF (runTicks L ks ψ) = runTicks (swapL L) (ks.map swapAxis) (swapF ψ) := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih =>
    intro ψ
    simp only [runTicks, List.map_cons]
    rw [ih, exchanging_two_axes_carries_a_tick]

/-! ### 12. The tube form with two axes exchanged -/

theorem half_step (a : ℤ) : (a + 2) / 2 = (a + 1) / 2 + (if a % 2 = 0 then 1 else 0) := by
  split <;> omega

theorem the_tube_form_with_two_axes_exchanged_is_the_tube_form_turned_over_up_to_a_turn_at_each_place
    (k : Fin 3) (p : V3) :
    swapL APFOne.TubeForm.tubeFormLinks k p = turnLinks k tubeTurn (negTube k) p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp only [swapL, swapAxis, turnLinks, negTube, APFOne.TubeForm.tubeFormLinks, tubeTurn, swapV, ahead]
    have h := half_step p.x
    rw [show p.x + 1 + 1 = p.x + 2 by ring, h]
    by_cases hx : p.x % 2 = 0
    · simp [hx]; ring
    · simp [hx]
  · simp only [swapL, swapAxis, turnLinks, negTube, APFOne.TubeForm.tubeFormLinks, tubeTurn, swapV, ahead]
    have h := half_step p.y
    rw [show p.y + 1 + 1 = p.y + 2 by ring, h]
    by_cases hy : p.y % 2 = 0
    · simp [hy]; ring
    · simp [hy]
  · simp only [swapL, swapAxis, turnLinks, negTube, APFOne.TubeForm.tubeFormLinks, tubeTurn, swapV, ahead]
    simp
  · omega

/-! ### 13. and 14. The tube form's runs with two axes exchanged, and the grid's round undone -/

theorem turned_links_carry_a_run (g : V3 → ZMod 4) (M : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (φ : V3 → Num4),
      runTicks (fun k => turnLinks k g (M k)) ks (turnAtEach g φ) = turnAtEach g (runTicks M ks φ) := by
  intro ks
  induction ks with
  | nil => intro φ; rfl
  | cons k ks ih =>
    intro φ
    simp only [runTicks]
    rw [the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place, ih]

theorem exchanging_two_axes_and_turning_each_place_carries_the_tube_forms_runs_to_the_tube_form_turned_over
    (ks : List (Fin 3)) (φ : V3 → Num4) :
    swapF (runTicks APFOne.TubeForm.tubeFormLinks ks (swapF (turnAtEach tubeTurn φ))) =
      turnAtEach tubeTurn (runTicks negTube (ks.map swapAxis) φ) := by
  rw [exchanging_two_axes_carries_a_run]
  have hL : swapL APFOne.TubeForm.tubeFormLinks = fun k => turnLinks k tubeTurn (negTube k) := by
    funext k p
    exact the_tube_form_with_two_axes_exchanged_is_the_tube_form_turned_over_up_to_a_turn_at_each_place k p
  have hs : swapF (swapF (turnAtEach tubeTurn φ)) = turnAtEach tubeTurn φ := rfl
  rw [hs, hL, turned_links_carry_a_run]

theorem undoing_the_grids_round_under_the_tube_form (φ : V3 → Num4) :
    walkBack APFOne.TubeForm.tubeFormLinks [0, 1, 2]
        (atEach frame (atEach relay (swapF (turnAtEach tubeTurn φ)))) =
      atEach (iTurn^[3]) (atEach frame (atEach relay
        (swapF (turnAtEach tubeTurn (runTicks negTube [2, 0, 1] φ))))) := by
  rw [undoing_a_run_reverses_its_axes_through_the_same_links]
  have h := exchanging_two_axes_and_turning_each_place_carries_the_tube_forms_runs_to_the_tube_form_turned_over
    [2, 1, 0] φ
  have h2 : runTicks APFOne.TubeForm.tubeFormLinks [2, 1, 0] (swapF (turnAtEach tubeTurn φ)) =
      swapF (turnAtEach tubeTurn (runTicks negTube ([2, 1, 0].map swapAxis) φ)) := by
    rw [← h]; rfl
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length_cons,
    List.length_nil] at *
  rw [h2]
  rfl

end APFSib.Undoing
