/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_no_reversal_of_the_tube_forms_kind_undoes_the_nudged_links_the_recipe_works_through_any_links_kept_by_the_exchange_and_the_nudge_is_kept_by_none
title: No reversal of the tube form's kind undoes the nudged links: the recipe works through any links kept by
 the exchange, and the nudge is kept by none
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 14:43 Pacific (see the definition file). Builds on this packet's undoing,
 local-reversal and echo-breaks theorems, and on row 497 (run_mirF).
status: PROVED from the definitions named; no input is used. Eight values are reckoned by the kernel (decide
 +kernel; no compiled evaluation). Research, under record 196.
statement: in words. The recipe rhoWith L g is the tube form's reversal built for the links L with the frame g.
 L is kept by the exchange with g when the links with the first two axes exchanged are the links turned over,
 changed by the turn g at each place. The nudged links are the tube form with one extra quarter turn on one link.
 1. The recipe works for kept links. If L is kept by the exchange with g, a round run forward on the recipe's
    field is the recipe's field of the round walked back, for every field; so the echo through L is exact. The
    tube form is kept with the frame tubeTurn, and its reversal map rho is its recipe.
 2. Kept links turn every square over: the count around the exchanged square is the count around the square,
    turned over. (A turn at each place leaves every square's count.)
 3. A nudge is kept by no exchange. For a nudge on any axis at any place, the nudged tube form read from places
    moved by any c' (so the exchange about any place) is kept with no frame: the square at the nudged link that
    has the third axis is turned by the nudge, and its exchanged square is not.
 4. Through the nudged links no frame makes the recipe reverse a round. For the witness, one extra quarter turn
    on the first-axis link from (1, 0, 1) to (2, 0, 1), and for every frame g, it is not the case that a round
    run forward on the recipe's field is the recipe's field of the round walked back for every field. Two units,
    at (0, 1, 2) and (-2, 1, 2), read at (0, -1, 0) and (2, -1, 0), each fix one difference of the frame:
    g(0, -1, 1) - g(1, 0, 2) = 0, g(2, -1, 1) - g(1, 0, 2) = 1, g(0, -1, 1) - g(1, -2, 2) = 1 and
    g(2, -1, 1) - g(1, -2, 2) = 1. Round the loop of these four places the differences cannot all hold.
note: What it shows. The echo's failure through the nudge (the echo-breaks file) is not a poor choice of frame.
 No turn at each place repairs the recipe for the nudged links, at the map level about the origin's line; and
 no exchange about any place keeps the nudged links at all, so the recipe has nothing to be built from. What it
 does not show: that reversals of other kinds fail (another reflection, such as one axis turned back; the third
 tick through other links; a turn at each place after the mirror; maps not of the recipe's shape); the map-level
 failure about centres off the origin's line (only the symmetry-level failure is typed there); anything at scale.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheReversalRecipeWithAnyFrameAndLinksKeptByTheExchangeOfTwoAxesUpToATurnAtEachPlace
import Theorems.Thm_APFSib_the_echo_breaks_one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds_and_the_same_turn_past_the_reach_does_not

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-! ### A. The recipe works for any links kept by the exchange -/

/-- The tube form's reversal map is the recipe built for the tube form with the frame tubeTurn. -/
theorem rho_is_the_recipe_for_the_tube_form : rho = rhoWith APFOne.TubeForm.tubeFormLinks tubeTurn := rfl

/-- The tube form is kept by the exchange, with the frame tubeTurn. -/
theorem the_tube_form_is_kept_by_the_swap : KeptByTheSwap APFOne.TubeForm.tubeFormLinks tubeTurn := fun k p =>
  the_tube_form_with_two_axes_exchanged_is_the_tube_form_turned_over_up_to_a_turn_at_each_place k p

/-- For kept links, exchanging the first two axes and turning each place back carries a run through the links
to the run through the links turned over along the exchanged axes. -/
theorem the_exchange_and_the_turn_carry_runs_through_kept_links (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4)
    (hK : KeptByTheSwap L g) (ks : List (Fin 3)) (X : V3 → Num4) :
    turnAtEach (fun p => -g p) (swapF (runTicks L ks X)) =
      runTicks (APFOne.TheHandOfAPlace.negL L) (ks.map swapAxis) (turnAtEach (fun p => -g p) (swapF X)) := by
  have hL : swapL L = fun k => turnLinks k g (APFOne.TheHandOfAPlace.negL L k) := by
    funext k p; exact hK k p
  set Y := turnAtEach (fun p => -g p) (swapF X) with hYdef
  have hY : swapF X = turnAtEach g Y := by
    funext p; simp only [hYdef, turnAtEach]; rw [iPow_iPow, add_neg_cancel, iPow_zero]
  rw [exchanging_two_axes_carries_a_run, hL, hY, turned_links_carry_a_run, turnAtEach_cancel]

/-- The mirror carries a round through any links turned over to the round through the links. -/
theorem the_mirror_of_a_round_through_links_turned_over (L : Fin 3 → V3 → ZMod 4) (Z : V3 → Num4) :
    APFOne.TheHandOfAPlace.mirF 0 (runTicks (APFOne.TheHandOfAPlace.negL L) roundList Z) =
      runTicks L roundList (APFOne.TheHandOfAPlace.mirF 3 Z) := by
  rw [runTicks_is_the_worlds_run, runTicks_is_the_worlds_run]
  have h := APFOne.TheHandOfAPlace.run_mirF L
    (roundList.map APFOne.AWaysCarrying.WorldStep.tick) (moveless_ticks _) 3 Z
  rw [h]
  rfl

/-- The mirror takes a common quarter turn to the opposite turn. -/
theorem mirF_iPow (n : ZMod 4) (φ : V3 → Num4) : APFOne.TheHandOfAPlace.mirF 0 (atEach (iPow n) φ) =
    atEach (iPow (-n)) (APFOne.TheHandOfAPlace.mirF 0 φ) := by
  funext p
  simp only [APFOne.TheHandOfAPlace.mirF, atEach]
  rw [show APFOne.TheHandOfAPlace.mirN (iPow n (φ p)) = iPow (-n) (APFOne.TheHandOfAPlace.mirN (φ p)) from by
    rcases APFOne.TheHandOfAPlace.iPow_lit n with rfl | rfl | rfl | rfl
    · rfl
    · show APFOne.TheHandOfAPlace.mirN (iTurn (φ p)) = _
      rw [APFOne.TheHandOfAPlace.mirN_iTurn]; rfl
    · show APFOne.TheHandOfAPlace.mirN (iTurn (iTurn (φ p))) = _
      rw [APFOne.TheHandOfAPlace.mirN_iTurn, APFOne.TheHandOfAPlace.mirN_iTurn, iPow_iPow]; rfl
    · show APFOne.TheHandOfAPlace.mirN (iTurn (iTurn (iTurn (φ p)))) = _
      rw [APFOne.TheHandOfAPlace.mirN_iTurn, APFOne.TheHandOfAPlace.mirN_iTurn,
        APFOne.TheHandOfAPlace.mirN_iTurn, iPow_iPow, iPow_iPow]; rfl]
  rw [iPow_iPow, iPow_iPow, add_comm]

/-- The recipe takes twice a field to twice its image. -/
theorem rhoWith_twice (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) (ψ : V3 → Num4) :
    rhoWith L g (atEach twice ψ) = atEach twice (rhoWith L g ψ) := by
  unfold rhoWith
  have h1 : atEach frame (atEach relay (atEach twice ψ)) = atEach twice (atEach frame (atEach relay ψ)) := by
    funext p; simp only [atEach]; rw [relay_twice, frame_twice]
  have h2 : ∀ φ : V3 → Num4, swapF (atEach twice φ) = atEach twice (swapF φ) := fun φ => rfl
  have h3 : ∀ (g : V3 → ZMod 4) (φ : V3 → Num4), turnAtEach g (atEach twice φ) = atEach twice (turnAtEach g φ) := by
    intro g φ; funext p; simp only [turnAtEach, atEach]; rw [iPow_comm twice twice_iTurn]
  rw [h1, h2, h3, tick_twice, mirF_twice]

theorem rhoWith_twice_iterate (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) (m : ℕ) :
    ∀ ψ : V3 → Num4, rhoWith L g (atEach (twice^[m]) ψ) = atEach (twice^[m]) (rhoWith L g ψ) := by
  induction m with
  | zero => intro ψ; rfl
  | succ m ih =>
    intro ψ
    have e : ∀ φ : V3 → Num4, atEach (twice^[m + 1]) φ = atEach (twice^[m]) (atEach twice φ) := by
      intro φ; funext p; simp only [atEach, Function.iterate_succ_apply]
    rw [e, ih, rhoWith_twice, e]

/-- For any links kept by the exchange with the frame g, a round run forward on the field the recipe gives is
the recipe's field of the round walked back. -/
theorem the_recipe_reverses_a_round_through_any_links_kept_by_the_exchange (L : Fin 3 → V3 → ZMod 4)
    (g : V3 → ZMod 4) (hK : KeptByTheSwap L g) (ψ : V3 → Num4) :
    runTicks L roundList (rhoWith L g ψ) = rhoWith L g (walkBack L roundList ψ) := by
  set Phi : (V3 → Num4) → V3 → Num4 := fun φ => atEach frame (atEach relay φ) with hPhi
  set sig : (V3 → Num4) → V3 → Num4 := fun φ => turnAtEach (fun p => -g p) (swapF φ) with hsig
  have hPP : ∀ φ, Phi (Phi φ) = atEach twice φ := by
    intro φ; funext p; simp only [hPhi, atEach]; exact the_frame_taken_twice_is_twice_the_number (φ p)
  have hW : atEach twice (walkBack L roundList ψ) = atEach (iPow 3) (Phi (runTicks L [2, 1, 0] (Phi ψ))) := by
    rw [← walkBack_twice, ← hPP ψ, undoing_a_run_reverses_its_axes_through_the_same_links]
    rfl
  have hrho : ∀ φ, rhoWith L g φ = APFOne.TheHandOfAPlace.mirF 0
      (tickThrough 2 (APFOne.TheHandOfAPlace.negL L 2) (sig (Phi φ))) := fun φ => rfl
  have hPhiI : ∀ (n : ZMod 4) φ, Phi (atEach (iPow n) φ) = atEach (iPow n) (Phi φ) := by
    intro n φ; funext p; simp only [hPhi, atEach]
    rw [relay_iPow, iPow_comm frame frame_iTurn]
  have hsigI : ∀ (n : ZMod 4) φ, sig (atEach (iPow n) φ) = atEach (iPow n) (sig φ) := by
    intro n φ; funext p; simp only [hsig, turnAtEach, swapF, atEach]; rw [iPow_iPow, iPow_iPow, add_comm]
  have hsigT : ∀ φ, sig (atEach twice φ) = atEach twice (sig φ) := by
    intro φ; funext p; simp only [hsig, turnAtEach, swapF, atEach]; rw [iPow_comm twice twice_iTurn]
  set Y := runTicks L [2, 1, 0] (Phi ψ) with hY
  have hs : sig Y = runTicks (APFOne.TheHandOfAPlace.negL L) [2, 0, 1] (sig (Phi ψ)) := by
    have hm : ([2, 1, 0] : List (Fin 3)).map swapAxis = [2, 0, 1] := rfl
    have := the_exchange_and_the_turn_carry_runs_through_kept_links L g hK [2, 1, 0] (Phi ψ)
    rw [hm] at this
    rw [hY]
    exact this
  have s3 : rhoWith L g (atEach (iPow 3) (Phi Y)) = atEach (iPow (-3)) (rhoWith L g (Phi Y)) := by
    rw [hrho, hrho, hPhiI, hsigI, tick_iPow, mirF_iPow]
  have s4 : rhoWith L g (Phi Y) = atEach twice (APFOne.TheHandOfAPlace.mirF 0
      (tickThrough 2 (APFOne.TheHandOfAPlace.negL L 2) (sig Y))) := by
    rw [hrho, hPP, hsigT, tick_twice, mirF_twice]
  have s5 : APFOne.TheHandOfAPlace.mirF 0 (tickThrough 2 (APFOne.TheHandOfAPlace.negL L 2) (sig Y)) =
      atEach (iPow 3) (runTicks L roundList (rhoWith L g ψ)) := by
    rw [hs, the_third_tick_carries_the_shifted_round (APFOne.TheHandOfAPlace.negL L),
      the_mirror_of_a_round_through_links_turned_over, mirF_shift 3,
      runTicks_atEach (iPow 3) (fun k lnk φ => tick_iPow k lnk 3 φ)]
    rfl
  have key : atEach twice (rhoWith L g (walkBack L roundList ψ)) =
      atEach twice (runTicks L roundList (rhoWith L g ψ)) := by
    rw [← rhoWith_twice, hW, s3, s4, s5]
    funext p
    simp only [atEach]
    rw [← iPow_comm twice twice_iTurn, iPow_iPow, show (-3 + 3 : ZMod 4) = 0 from by decide, iPow_zero]
  funext p
  exact (twice_injective (congrFun key p)).symm

/-- For kept links, n rounds forward on the recipe's field are the recipe's field of n rounds walked back. -/
theorem rounds_forward_on_the_recipes_field_through_kept_links (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4)
    (hK : KeptByTheSwap L g) (n : ℕ) :
    ∀ ψ : V3 → Num4, runRounds L n (rhoWith L g ψ) = rhoWith L g (walkBackRounds L n ψ) := by
  induction n with
  | zero => intro ψ; rfl
  | succ n ih =>
    intro ψ
    show (runTicks _ roundList)^[n + 1] (rhoWith L g ψ) = rhoWith L g ((walkBack _ roundList)^[n + 1] ψ)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      the_recipe_reverses_a_round_through_any_links_kept_by_the_exchange L g hK]
    exact ih _

/-- The echo through any links kept by the exchange. -/
theorem the_echo_through_any_links_kept_by_the_exchange (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4)
    (hK : KeptByTheSwap L g) (n : ℕ) (ψ : V3 → Num4) :
    runRounds L n (rhoWith L g (runRounds L n ψ)) = atEach (twice^[3 * n]) (rhoWith L g ψ) := by
  rw [rounds_forward_on_the_recipes_field_through_kept_links L g hK, rounds_walked_back_after_the_rounds,
    rhoWith_twice_iterate]

/-! ### B. Kept links turn every square over; a nudge is kept by no exchange about any place -/

theorem swapV_ahead (j : Fin 3) (p : V3) : swapV (ahead j p) = ahead (swapAxis j) (swapV p) := by
  rw [ahead_swapV, swapAxis_swapAxis]

/-- The count around a square of the links with two axes exchanged is the count around the exchanged square. -/
theorem the_squares_of_links_with_two_axes_exchanged (L : Fin 3 → V3 → ZMod 4) (j k : Fin 3) (p : V3) :
    squareCount (swapL L) j k p = squareCount L (swapAxis j) (swapAxis k) (swapV p) := by
  simp only [squareCount, swapL, swapV_ahead]

/-- Links kept by the exchange turn every square over: the count around the exchanged square is the count
around the square turned over. -/
theorem links_kept_by_the_exchange_turn_every_square_over (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4)
    (hK : KeptByTheSwap L g) (j k : Fin 3) (p : V3) :
    squareCount L (swapAxis j) (swapAxis k) (swapV p) = -squareCount L j k p := by
  rw [← the_squares_of_links_with_two_axes_exchanged]
  have hL : swapL L = fun i => turnLinks i g (APFOne.TheHandOfAPlace.negL L i) := by
    funext i q; exact hK i q
  rw [hL, a_change_of_frame_leaves_every_square]
  simp only [squareCount, APFOne.TheHandOfAPlace.negL]
  ring

/-- The nudged tube form read from places moved by c'. -/
theorem the_nudged_tube_form_read_from_moved_places (k0 : Fin 3) (c c' : V3) (k : Fin 3) (q : V3) :
    APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c) k q =
      APFOne.TubeForm.tubeFormLinks k (APFOne.TheHandOfAPlace.shiftV q c') +
        if k = k0 ∧ q.x + c'.x = c.x ∧ q.y + c'.y = c.y ∧ q.z + c'.z = c.z then 1 else 0 := rfl

/-- No exchange about any place keeps the tube form nudged on a first-axis link. -/
theorem no_exchange_keeps_a_first_axis_nudge (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptByTheSwap (APFOne.TheHandOfAPlace.pullL c' (nudgedTube 0 c)) g := by
  intro hK
  have h := links_kept_by_the_exchange_turn_every_square_over _ g hK 0 2 ⟨c.x - c'.x, c.y - c'.y, c.z - c'.z⟩
  rw [show swapAxis 0 = 1 from rfl, show swapAxis 2 = 2 from rfl] at h
  simp [squareCount, the_nudged_tube_form_read_from_moved_places, swapV, ahead,
    APFOne.TubeForm.tubeFormLinks, APFOne.TheHandOfAPlace.shiftV] at h
  rw [if_neg (by omega)] at h
  revert h; decide

/-- No exchange about any place keeps the tube form nudged on a second-axis link. -/
theorem no_exchange_keeps_a_second_axis_nudge (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptByTheSwap (APFOne.TheHandOfAPlace.pullL c' (nudgedTube 1 c)) g := by
  intro hK
  have h := links_kept_by_the_exchange_turn_every_square_over _ g hK 1 2 ⟨c.x - c'.x, c.y - c'.y, c.z - c'.z⟩
  rw [show swapAxis 1 = 0 from rfl, show swapAxis 2 = 2 from rfl] at h
  simp [squareCount, the_nudged_tube_form_read_from_moved_places, swapV, ahead,
    APFOne.TubeForm.tubeFormLinks, APFOne.TheHandOfAPlace.shiftV] at h
  rw [if_neg (by omega)] at h
  revert h; decide

/-- No exchange about any place keeps the tube form nudged on a third-axis link. -/
theorem no_exchange_keeps_a_third_axis_nudge (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptByTheSwap (APFOne.TheHandOfAPlace.pullL c' (nudgedTube 2 c)) g := by
  intro hK
  have h := links_kept_by_the_exchange_turn_every_square_over _ g hK 2 0 ⟨c.x - c'.x, c.y - c'.y, c.z - c'.z⟩
  rw [show swapAxis 2 = 2 from rfl, show swapAxis 0 = 1 from rfl] at h
  simp [squareCount, the_nudged_tube_form_read_from_moved_places, swapV, ahead,
    APFOne.TubeForm.tubeFormLinks, APFOne.TheHandOfAPlace.shiftV] at h
  rw [if_neg (show ¬ (c.x - c'.x + 1 + c'.x = c.x) by omega),
    if_neg (show ¬ (c.y - c'.y + c'.x = c.x ∧ c.x - c'.x + 1 + c'.y = c.y) by omega)] at h
  split_ifs at h <;> first | (revert h; decide) | (ring_nf at h; revert h; decide)

/-- No exchange of the first two axes, about any place, keeps a nudged tube form, with any frame. -/
theorem no_exchange_about_any_place_keeps_a_nudged_tube_form (k0 : Fin 3) (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptByTheSwap (APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c)) g := by
  fin_cases k0
  · exact no_exchange_keeps_a_first_axis_nudge c c' g
  · exact no_exchange_keeps_a_second_axis_nudge c c' g
  · exact no_exchange_keeps_a_third_axis_nudge c c' g

/-! ### C. Through the nudged links no frame makes the recipe reverse a round -/

theorem iPow_nought (n : ZMod 4) : iPow n ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  rcases APFOne.TheHandOfAPlace.iPow_lit n with rfl | rfl | rfl | rfl <;> rfl

/-- On a unit at one place, the recipe with a frame is the recipe with no frame, turned at every place by the
frame's value at the exchanged place. -/
theorem the_recipe_on_a_unit (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) (q : V3) :
    rhoWith L g (unitAt q) = atEach (iPow (g (swapV q))) (rhoWith L (fun _ => 0) (unitAt q)) := by
  set X := swapF (atEach frame (atEach relay (unitAt q))) with hXdef
  have hX : turnAtEach (fun p => -g p) X = atEach (iPow (-g (swapV q))) (turnAtEach (fun _ => -(0 : ZMod 4)) X) := by
    funext p
    simp only [turnAtEach, atEach, neg_zero, iPow_zero]
    by_cases hp : p = swapV q
    · rw [hp]
    · have h0 : X p = ⟨0, 0, 0, 0⟩ := by
        simp only [hXdef, swapF, atEach, unitAt]
        rw [if_neg]
        · rfl
        · rintro ⟨h1, h2, h3⟩
          apply hp
          ext <;> simp only [swapV] at h1 h2 h3 ⊢ <;> omega
      rw [h0, iPow_nought, iPow_nought]
  show APFOne.TheHandOfAPlace.mirF 0 (tickThrough 2 (APFOne.TheHandOfAPlace.negL L 2) (turnAtEach (fun p => -g p) X)) =
    atEach (iPow (g (swapV q))) (APFOne.TheHandOfAPlace.mirF 0
      (tickThrough 2 (APFOne.TheHandOfAPlace.negL L 2) (turnAtEach (fun _ => -(0 : ZMod 4)) X)))
  rw [hX, tick_iPow, mirF_iPow, neg_neg]

/-- So a round run forward on it is turned the same way. -/
theorem a_round_on_the_recipe_on_a_unit (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) (q x : V3) :
    runTicks L roundList (rhoWith L g (unitAt q)) x =
      iPow (g (swapV q)) (runTicks L roundList (rhoWith L (fun _ => 0) (unitAt q)) x) := by
  rw [the_recipe_on_a_unit, runTicks_atEach (iPow _) (fun k lnk φ => tick_iPow k lnk _ φ)]
  rfl

/-- The recipe's field at a place, written out. -/
theorem the_recipe_at_a_place (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) (ψ : V3 → Num4) (x : V3) :
    rhoWith L g ψ x = iPow (0 + APFOne.TheHandOfAPlace.par x) (APFOne.TheHandOfAPlace.mirN
      (trueFrom (iPow (APFOne.TheHandOfAPlace.negL L 2 (behind 2 x))
          (relay (iPow (-g (behind 2 x)) (atEach frame (atEach relay ψ) (swapV (behind 2 x))))))
        (iPow (-(APFOne.TheHandOfAPlace.negL L 2 x))
          (relay (iPow (-g (ahead 2 x)) (atEach frame (atEach relay ψ) (swapV (ahead 2 x)))))))) := rfl

theorem the_nudged_third_axis_links_turned_over_are_nought (c : V3) (y : V3) :
    APFOne.TheHandOfAPlace.negL (nudgedTube 0 c) 2 y = 0 := by
  simp [APFOne.TheHandOfAPlace.negL, nudgedTube, APFOne.TubeForm.tubeFormLinks]

theorem iPow_one' (q : Num4) : iPow 1 q = iTurn q := rfl
theorem iPow_two' (q : Num4) : iPow 2 q = iTurn (iTurn q) := rfl
theorem iPow_three' (q : Num4) : iPow 3 q = iTurn (iTurn (iTurn q)) := rfl
theorem neg_one_z4 : (-1 : ZMod 4) = 3 := by decide
theorem neg_two_z4 : (-2 : ZMod 4) = 2 := by decide
theorem neg_three_z4 : (-3 : ZMod 4) = 1 := by decide

/-! Four values reckoned by the kernel: the round on the recipe's field with no frame, at two places, for units
at two places; and the frame's field of the round walked back, read where the third-axis tick takes it. -/

theorem forward_1_1 : runTicks (nudgedTube 0 ⟨1, 0, 1⟩) roundList
    (rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) (fun _ => 0) (unitAt ⟨0, 1, 2⟩)) ⟨0, -1, 0⟩ = ⟨0, 0, 0, 2⟩ := by
  ext <;> decide +kernel
theorem forward_1_2 : runTicks (nudgedTube 0 ⟨1, 0, 1⟩) roundList
    (rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) (fun _ => 0) (unitAt ⟨0, 1, 2⟩)) ⟨2, -1, 0⟩ = ⟨0, 0, 0, 2⟩ := by
  ext <;> decide +kernel
theorem forward_2_1 : runTicks (nudgedTube 0 ⟨1, 0, 1⟩) roundList
    (rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) (fun _ => 0) (unitAt ⟨-2, 1, 2⟩)) ⟨0, -1, 0⟩ = ⟨0, 0, -2, 0⟩ := by
  ext <;> decide +kernel
theorem forward_2_2 : runTicks (nudgedTube 0 ⟨1, 0, 1⟩) roundList
    (rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) (fun _ => 0) (unitAt ⟨-2, 1, 2⟩)) ⟨2, -1, 0⟩ = ⟨0, 0, 2, 0⟩ := by
  ext <;> decide +kernel
theorem back_1_1 : atEach frame (atEach relay (walkBack (nudgedTube 0 ⟨1, 0, 1⟩) roundList (unitAt ⟨0, 1, 2⟩)))
    (swapV (ahead 2 ⟨0, -1, 0⟩)) = ⟨0, 0, 0, 2⟩ := by
  ext <;> decide +kernel
theorem back_1_2 : atEach frame (atEach relay (walkBack (nudgedTube 0 ⟨1, 0, 1⟩) roundList (unitAt ⟨0, 1, 2⟩)))
    (swapV (ahead 2 ⟨2, -1, 0⟩)) = ⟨0, 0, 2, 0⟩ := by
  ext <;> decide +kernel
theorem back_2_1 : atEach frame (atEach relay (walkBack (nudgedTube 0 ⟨1, 0, 1⟩) roundList (unitAt ⟨-2, 1, 2⟩)))
    (swapV (ahead 2 ⟨0, -1, 0⟩)) = ⟨2, 0, 0, 0⟩ := by
  ext <;> decide +kernel
theorem back_2_2 : atEach frame (atEach relay (walkBack (nudgedTube 0 ⟨1, 0, 1⟩) roundList (unitAt ⟨-2, 1, 2⟩)))
    (swapV (ahead 2 ⟨2, -1, 0⟩)) = ⟨2, 0, 0, 0⟩ := by
  ext <;> decide +kernel

/-- What one place's against parts say of the frame, in each of the four readings. -/
theorem the_frame_read_at_1_1 (a b : ZMod 4) (wq : Num4)
    (h : iPow a ⟨0, 0, 0, 2⟩ = iPow (0 + APFOne.TheHandOfAPlace.par ⟨0, -1, 0⟩)
      (APFOne.TheHandOfAPlace.mirN (trueFrom wq (iPow (-0) (relay (iPow (-b) ⟨0, 0, 0, 2⟩)))))) : b - a = 0 := by
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  rw [show APFOne.TheHandOfAPlace.par ⟨0, -1, 0⟩ = 3 from by decide +kernel] at hy hz
  rcases APFOne.TheHandOfAPlace.iPow_lit a with rfl | rfl | rfl | rfl <;>
    rcases APFOne.TheHandOfAPlace.iPow_lit b with rfl | rfl | rfl | rfl <;>
    simp [iPow_zero, neg_one_z4, neg_two_z4, neg_three_z4, iPow_one', iPow_two', iPow_three', iTurn_apply, relay, trueFrom,
      APFOne.TheHandOfAPlace.mirN] at hy hz ⊢

theorem the_frame_read_at_1_2 (a b : ZMod 4) (wq : Num4)
    (h : iPow a ⟨0, 0, 0, 2⟩ = iPow (0 + APFOne.TheHandOfAPlace.par ⟨2, -1, 0⟩)
      (APFOne.TheHandOfAPlace.mirN (trueFrom wq (iPow (-0) (relay (iPow (-b) ⟨0, 0, 2, 0⟩)))))) : b - a = 1 := by
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  rw [show APFOne.TheHandOfAPlace.par ⟨2, -1, 0⟩ = 1 from by decide +kernel] at hy hz
  rcases APFOne.TheHandOfAPlace.iPow_lit a with rfl | rfl | rfl | rfl <;>
    rcases APFOne.TheHandOfAPlace.iPow_lit b with rfl | rfl | rfl | rfl <;>
    simp [iPow_zero, neg_one_z4, neg_two_z4, neg_three_z4, iPow_one', iPow_two', iPow_three', iTurn_apply, relay, trueFrom,
      APFOne.TheHandOfAPlace.mirN] at hy hz ⊢ <;> decide

theorem the_frame_read_at_2_1 (a b : ZMod 4) (wq : Num4)
    (h : iPow a ⟨0, 0, -2, 0⟩ = iPow (0 + APFOne.TheHandOfAPlace.par ⟨0, -1, 0⟩)
      (APFOne.TheHandOfAPlace.mirN (trueFrom wq (iPow (-0) (relay (iPow (-b) ⟨2, 0, 0, 0⟩)))))) : b - a = 1 := by
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  rw [show APFOne.TheHandOfAPlace.par ⟨0, -1, 0⟩ = 3 from by decide +kernel] at hy hz
  rcases APFOne.TheHandOfAPlace.iPow_lit a with rfl | rfl | rfl | rfl <;>
    rcases APFOne.TheHandOfAPlace.iPow_lit b with rfl | rfl | rfl | rfl <;>
    simp [iPow_zero, neg_one_z4, neg_two_z4, neg_three_z4, iPow_one', iPow_two', iPow_three', iTurn_apply, relay, trueFrom,
      APFOne.TheHandOfAPlace.mirN] at hy hz ⊢ <;> decide

theorem the_frame_read_at_2_2 (a b : ZMod 4) (wq : Num4)
    (h : iPow a ⟨0, 0, 2, 0⟩ = iPow (0 + APFOne.TheHandOfAPlace.par ⟨2, -1, 0⟩)
      (APFOne.TheHandOfAPlace.mirN (trueFrom wq (iPow (-0) (relay (iPow (-b) ⟨2, 0, 0, 0⟩)))))) : b - a = 1 := by
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  rw [show APFOne.TheHandOfAPlace.par ⟨2, -1, 0⟩ = 1 from by decide +kernel] at hy hz
  rcases APFOne.TheHandOfAPlace.iPow_lit a with rfl | rfl | rfl | rfl <;>
    rcases APFOne.TheHandOfAPlace.iPow_lit b with rfl | rfl | rfl | rfl <;>
    simp [iPow_zero, neg_one_z4, neg_two_z4, neg_three_z4, iPow_one', iPow_two', iPow_three', iTurn_apply, relay, trueFrom,
      APFOne.TheHandOfAPlace.mirN] at hy hz ⊢ <;> decide

/-- Through the nudged links, no frame makes the recipe reverse a round: for every frame g, a round run forward
on the recipe's field is not, for every field, the recipe's field of the round walked back. Two units, at
(0, 1, 2) and (-2, 1, 2), already show it. -/
theorem no_frame_makes_the_recipe_reverse_a_round_through_the_nudged_links (g : V3 → ZMod 4) :
    ¬ ∀ ψ : V3 → Num4, runTicks (nudgedTube 0 ⟨1, 0, 1⟩) roundList (rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) g ψ) =
      rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) g (walkBack (nudgedTube 0 ⟨1, 0, 1⟩) roundList ψ) := by
  intro h
  have E : ∀ q x : V3, iPow (g (swapV q)) (runTicks (nudgedTube 0 ⟨1, 0, 1⟩) roundList
      (rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) (fun _ => 0) (unitAt q)) x) =
      rhoWith (nudgedTube 0 ⟨1, 0, 1⟩) g (walkBack (nudgedTube 0 ⟨1, 0, 1⟩) roundList (unitAt q)) x := by
    intro q x
    rw [← a_round_on_the_recipe_on_a_unit]
    exact congrFun (h _) x
  have e11 := E ⟨0, 1, 2⟩ ⟨0, -1, 0⟩
  have e12 := E ⟨0, 1, 2⟩ ⟨2, -1, 0⟩
  have e21 := E ⟨-2, 1, 2⟩ ⟨0, -1, 0⟩
  have e22 := E ⟨-2, 1, 2⟩ ⟨2, -1, 0⟩
  rw [forward_1_1, the_recipe_at_a_place, the_nudged_third_axis_links_turned_over_are_nought, back_1_1] at e11
  rw [forward_1_2, the_recipe_at_a_place, the_nudged_third_axis_links_turned_over_are_nought, back_1_2] at e12
  rw [forward_2_1, the_recipe_at_a_place, the_nudged_third_axis_links_turned_over_are_nought, back_2_1] at e21
  rw [forward_2_2, the_recipe_at_a_place, the_nudged_third_axis_links_turned_over_are_nought, back_2_2] at e22
  have r11 := the_frame_read_at_1_1 _ _ _ e11
  have r12 := the_frame_read_at_1_2 _ _ _ e12
  have r21 := the_frame_read_at_2_1 _ _ _ e21
  have r22 := the_frame_read_at_2_2 _ _ _ e22
  have hc : (0 : ZMod 4) = 0 - 1 - 1 + 1 := by linear_combination r11 - r12 - r21 + r22
  exact absurd hc (by decide)

end APFSib.Undoing
