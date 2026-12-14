/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_local_reversal_under_the_tube_form_a_run_held_near_the_origin_is_undone_exactly_by_the_reversal_map_wherever_the_links_in_its_reach_are_the_tube_form
title: Local reversal under the tube form: a run held near the origin is undone exactly by the reversal map
 wherever the links in its reach are the tube form
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:48 and 13:53 Pacific (see the definition file). Builds on this packet's
 undoing theorems and on row 497 (run_mirF, the field's mirror through the links turned over).
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. A round is one tick along each axis in the grid's order 0, 1, 2. rho is the reversal map
 under the tube form; rhoFlat the one with no links.
 1. Finite reach. A tick moves a field held in the ball of radius r into the ball of radius r + 1, and through two
    links that agree in the ball of radius r + 1 it does the same. So a run of ticks of a field held in the ball
    of radius r is the same through any two links that agree in the ball of radius r plus its length, and is held
    in that ball.
 2. The reversal maps take a field held in the ball of radius r into the ball of radius r + 1.
 3. Time reversal under the tube form. A round run forward on the reversed field is the reversed field of the
    round walked back: runTicks tube round (rho psi) = rho (walkBack tube round psi). rho conjugates (through
    row 497's mirror), so it is antiunitary, the form of Wigner's time reversal.
 4. So n rounds run forward on the reversed field are the reversed field of n rounds walked back.
 5. The echo, under the tube form everywhere: run n rounds, reverse, run n rounds: the reversed start, doubled
    3n times (the scale of the relay's walk back).
 6. The local echo: the same holds through any links L whatever, for a field held in the ball of radius r,
    whenever L is the tube form in the ball of radius r + 6n + 1. Links outside that ball, however they differ,
    do not touch it.
 7. With no links: a round run forward on rhoFlat's field is the field of the round walked back, turned by the
    unit; rhoFlat is unitary (no mirror).
note: What it shows. The author's reading of 13:48 is typed in this form: under the tube form the world's
 reversal (the mirror with two axes exchanged) is exact for any process whose reach meets only tube-form links,
 and what lies outside its reach does not matter. Numerically (checks/numerics.out, item 5), links changed two
 places away spoil the echo and ten places away do not, over twelve rounds. What it does not show: that other
 objects' links break the reflection (only that agreement with the tube form near the process suffices);
 the reflection's line moved off the origin (the ball is about the origin, where the reflection's line passes;
 the move is not typed here); anything about makings. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Definitions.Def_APFSib_LocalReversalABallOfPlacesAFieldHeldInItLinksAgreeingInItRoundsOfTheGridAndTheReversalMaps
import Theorems.Thm_APFSib_undoing_a_tick_through_any_links_is_the_tick_through_the_same_links_in_one_frame_so_undoing_a_run_reverses_its_axes_and_turns_no_link_over
import Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-! ### Balls -/

theorem ball_mono {r s : ℕ} (h : r ≤ s) {p : V3} (hp : ball r p) : ball s p := by
  unfold ball at *
  have : (r : ℤ) ≤ s := by exact_mod_cast h
  linarith

theorem ball_of_adj (r : ℕ) (p q : V3) (h : |p.x - q.x| + |p.y - q.y| + |p.z - q.z| ≤ 1) :
    ball r q → ball (r + 1) p := by
  unfold ball
  intro hq
  have h1 := abs_sub_abs_le_abs_sub p.x q.x
  have h2 := abs_sub_abs_le_abs_sub p.y q.y
  have h3 := abs_sub_abs_le_abs_sub p.z q.z
  push_cast
  linarith

theorem ball_behind (k : Fin 3) (r : ℕ) (p : V3) : ball r (behind k p) → ball (r + 1) p := by
  apply ball_of_adj
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp [behind]
  · simp [behind]
  · simp [behind]
  · omega

theorem ball_ahead (k : Fin 3) (r : ℕ) (p : V3) : ball r (ahead k p) → ball (r + 1) p := by
  apply ball_of_adj
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp [ahead]
  · simp [ahead]
  · simp [ahead]
  · omega

theorem ball_swapV (r : ℕ) (p : V3) : ball r (swapV p) ↔ ball r p := by
  unfold ball swapV
  constructor <;> intro h <;> linarith

theorem agree_mono {L L' : Fin 3 → V3 → ZMod 4} {r s : ℕ} (h : r ≤ s) (hA : AgreeIn L L' s) : AgreeIn L L' r :=
  fun k p hp => hA k p (ball_mono h hp)

/-! ### Nought -/

theorem relay_zero : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by simp [relay]

/-! ### 1. Finite reach -/

theorem a_tick_reads_only_links_one_step_further (k : Fin 3) (lnk lnk' : V3 → ZMod 4) (ψ : V3 → Num4) (r : ℕ)
    (hψ : HeldIn ψ r) (hL : ∀ p, ball (r + 1) p → lnk p = lnk' p) :
    tickThrough k lnk ψ = tickThrough k lnk' ψ := by
  funext p
  simp only [tickThrough]
  have h1 : iPow (lnk (behind k p)) (relay (ψ (behind k p))) =
      iPow (lnk' (behind k p)) (relay (ψ (behind k p))) := by
    by_cases hb : ball r (behind k p)
    · rw [hL _ (ball_mono (Nat.le_succ r) hb)]
    · rw [hψ _ hb, relay_zero, iPow_zero_num, iPow_zero_num]
  have h2 : iPow (-(lnk p)) (relay (ψ (ahead k p))) = iPow (-(lnk' p)) (relay (ψ (ahead k p))) := by
    by_cases ha : ball r (ahead k p)
    · rw [hL p (ball_ahead k r p ha)]
    · rw [hψ _ ha, relay_zero, iPow_zero_num, iPow_zero_num]
  rw [h1, h2]

theorem a_tick_moves_a_held_field_one_step_out (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (r : ℕ)
    (hψ : HeldIn ψ r) : HeldIn (tickThrough k lnk ψ) (r + 1) := by
  intro p hp
  have hb : ¬ ball r (behind k p) := fun h => hp (ball_behind k r p h)
  have ha : ¬ ball r (ahead k p) := fun h => hp (ball_ahead k r p h)
  simp only [tickThrough]
  rw [hψ _ hb, hψ _ ha, relay_zero, iPow_zero_num, iPow_zero_num]
  rfl

theorem a_run_reads_only_links_in_its_reach (L L' : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (r : ℕ) (ψ : V3 → Num4), HeldIn ψ r → AgreeIn L L' (r + ks.length) →
      runTicks L ks ψ = runTicks L' ks ψ ∧ HeldIn (runTicks L ks ψ) (r + ks.length) := by
  intro ks
  induction ks with
  | nil => intro r ψ hψ _; exact ⟨rfl, by simpa [runTicks] using hψ⟩
  | cons k ks ih =>
    intro r ψ hψ hA
    have hlen : r + (k :: ks).length = r + 1 + ks.length := by simp; omega
    rw [hlen] at hA ⊢
    have ht : tickThrough k (L k) ψ = tickThrough k (L' k) ψ :=
      a_tick_reads_only_links_one_step_further k (L k) (L' k) ψ r hψ
        (fun p hp => hA k p (ball_mono (by omega) hp))
    have hh := a_tick_moves_a_held_field_one_step_out k (L k) ψ r hψ
    obtain ⟨he, hheld⟩ := ih (r + 1) _ hh hA
    refine ⟨?_, ?_⟩
    · show runTicks L ks (tickThrough k (L k) ψ) = runTicks L' ks (tickThrough k (L' k) ψ)
      rw [he, ht]
    · exact hheld

theorem rounds_read_only_links_in_their_reach (L L' : Fin 3 → V3 → ZMod 4) :
    ∀ (n r : ℕ) (ψ : V3 → Num4), HeldIn ψ r → AgreeIn L L' (r + 3 * n) →
      runRounds L n ψ = runRounds L' n ψ ∧ HeldIn (runRounds L n ψ) (r + 3 * n) := by
  intro n
  induction n with
  | zero => intro r ψ hψ _; exact ⟨rfl, by simpa [runRounds] using hψ⟩
  | succ n ih =>
    intro r ψ hψ hA
    have h1 := a_run_reads_only_links_in_its_reach L L' roundList r ψ hψ
      (agree_mono (by simp only [roundList, List.length_cons, List.length_nil]; omega) hA)
    simp only [roundList, List.length_cons, List.length_nil] at h1
    obtain ⟨he, hheld⟩ := h1
    have hA' : AgreeIn L L' (r + (0 + 1 + 1 + 1) + 3 * n) := agree_mono (by omega) hA
    obtain ⟨he2, hheld2⟩ := ih _ _ hheld hA'
    refine ⟨?_, ?_⟩
    · show (runTicks L roundList)^[n + 1] ψ = (runTicks L' roundList)^[n + 1] ψ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have : runTicks L roundList ψ = runTicks L' roundList ψ := he
      rw [← this]
      exact he2
    · show HeldIn ((runTicks L roundList)^[n + 1] ψ) (r + 3 * (n + 1))
      rw [Function.iterate_succ_apply]
      have e : r + 3 * (n + 1) = r + (0 + 1 + 1 + 1) + 3 * n := by omega
      rw [e]
      exact hheld2

/-! ### 2. The reversal maps keep a field near the origin -/

theorem held_atEach (f : Num4 → Num4) (hf : f ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (ψ : V3 → Num4) (r : ℕ)
    (hψ : HeldIn ψ r) : HeldIn (atEach f ψ) r := by
  intro p hp; simp only [atEach]; rw [hψ p hp, hf]

theorem held_swapF (ψ : V3 → Num4) (r : ℕ) (hψ : HeldIn ψ r) : HeldIn (swapF ψ) r := by
  intro p hp; exact hψ (swapV p) (fun h => hp ((ball_swapV r p).1 h))

theorem held_turnAtEach (g : V3 → ZMod 4) (ψ : V3 → Num4) (r : ℕ) (hψ : HeldIn ψ r) :
    HeldIn (turnAtEach g ψ) r := by
  intro p hp; simp only [turnAtEach]; rw [hψ p hp, iPow_zero_num]

theorem held_mirF (n : ZMod 4) (ψ : V3 → Num4) (r : ℕ) (hψ : HeldIn ψ r) :
    HeldIn (APFOne.TheHandOfAPlace.mirF n ψ) r := by
  intro p hp; simp only [APFOne.TheHandOfAPlace.mirF]; rw [hψ p hp, APFOne.TheHandOfAPlace.mirN_zero, iPow_zero_num]

theorem frame_relay_zero : frame (relay ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩ := by simp [frame, relay]

theorem the_reversal_map_keeps_a_field_near_the_origin (ψ : V3 → Num4) (r : ℕ) (hψ : HeldIn ψ r) :
    HeldIn (rho ψ) (r + 1) := by
  unfold rho
  apply held_mirF
  apply a_tick_moves_a_held_field_one_step_out
  apply held_turnAtEach
  apply held_swapF
  have : atEach frame (atEach relay ψ) = atEach (fun q => frame (relay q)) ψ := rfl
  rw [this]
  exact held_atEach (fun q => frame (relay q)) frame_relay_zero ψ r hψ

/-! ### Commuting lemmas -/

theorem frame_iTurn (q : Num4) : frame (iTurn q) = iTurn (frame q) := by
  rw [iTurn_apply, iTurn_apply]; simp only [frame]

theorem frame_twice (q : Num4) : frame (twice q) = twice (frame q) := by
  simp only [frame, twice]; ext <;> simp

theorem relay_twice (q : Num4) : relay (twice q) = twice (relay q) := by
  simp only [relay, twice]; ext <;> simp <;> ring

theorem mirN_twice (q : Num4) : APFOne.TheHandOfAPlace.mirN (twice q) = twice (APFOne.TheHandOfAPlace.mirN q) := by
  simp only [APFOne.TheHandOfAPlace.mirN, twice]; ext <;> simp

theorem twice_injective {a b : Num4} (h : twice a = twice b) : a = b := by
  simp only [twice, Num4.mk.injEq] at h
  ext <;> omega

theorem tick_twice (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (atEach twice ψ) = atEach twice (tickThrough k lnk ψ) := by
  funext p
  simp only [tickThrough, atEach]
  rw [relay_twice, relay_twice, ← iPow_comm twice twice_iTurn, ← iPow_comm twice twice_iTurn, ← twice_trueFrom]

theorem tick_iTurn (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (atEach iTurn ψ) = atEach iTurn (tickThrough k lnk ψ) := by
  funext p
  simp only [tickThrough, atEach]
  rw [the_relay_commutes_with_the_quarter_turn, the_relay_commutes_with_the_quarter_turn,
    ← iPow_comm iTurn iTurn_iTurn_comm, ← iPow_comm iTurn iTurn_iTurn_comm, ← iTurn_trueFrom]

theorem runTicks_atEach (f : Num4 → Num4)
    (hf : ∀ (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4), tickThrough k lnk (atEach f ψ) = atEach f (tickThrough k lnk ψ))
    (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4), runTicks L ks (atEach f ψ) = atEach f (runTicks L ks ψ) := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih => intro ψ; simp only [runTicks]; rw [hf, ih]

theorem walkBack_twice (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4), walkBack L ks (atEach twice ψ) = atEach twice (walkBack L ks ψ) := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih => intro ψ; simp only [walkBack]; rw [ih, tickBack_twice]

theorem walkBack_twice_iterate (L : Fin 3 → V3 → ZMod 4) (ks : List (Fin 3)) (m : ℕ) :
    ∀ ψ : V3 → Num4, walkBack L ks (atEach (twice^[m]) ψ) = atEach (twice^[m]) (walkBack L ks ψ) := by
  induction m with
  | zero => intro ψ; rfl
  | succ m ih =>
    intro ψ
    have e : ∀ φ : V3 → Num4, atEach (twice^[m + 1]) φ = atEach (twice^[m]) (atEach twice φ) := by
      intro φ; funext p; simp only [atEach, Function.iterate_succ_apply]
    rw [e, ih, walkBack_twice, e]

theorem iPow_iPow (a b : ZMod 4) (q : Num4) : iPow a (iPow b q) = iPow (a + b) q := (iPow_add a b q).symm

theorem turnAtEach_cancel (g : V3 → ZMod 4) (ψ : V3 → Num4) :
    turnAtEach (fun p => -g p) (turnAtEach g ψ) = ψ := by
  funext p; simp only [turnAtEach]; rw [iPow_iPow, neg_add_cancel, iPow_zero]

theorem mirF_iTurn (ψ : V3 → Num4) :
    APFOne.TheHandOfAPlace.mirF 0 (atEach iTurn ψ) = atEach (iPow 3) (APFOne.TheHandOfAPlace.mirF 0 ψ) := by
  funext p
  simp only [APFOne.TheHandOfAPlace.mirF, atEach]
  rw [APFOne.TheHandOfAPlace.mirN_iTurn, iPow_iPow, iPow_iPow, add_comm]

theorem mirF_twice (ψ : V3 → Num4) :
    APFOne.TheHandOfAPlace.mirF 0 (atEach twice ψ) = atEach twice (APFOne.TheHandOfAPlace.mirF 0 ψ) := by
  funext p
  simp only [APFOne.TheHandOfAPlace.mirF, atEach]
  rw [mirN_twice, iPow_comm twice twice_iTurn]

theorem mirF_shift (n : ZMod 4) (ψ : V3 → Num4) :
    APFOne.TheHandOfAPlace.mirF n ψ = atEach (iPow n) (APFOne.TheHandOfAPlace.mirF 0 ψ) := by
  funext p
  simp only [APFOne.TheHandOfAPlace.mirF, atEach]
  rw [iPow_iPow, zero_add]

theorem rho_twice (ψ : V3 → Num4) : rho (atEach twice ψ) = atEach twice (rho ψ) := by
  unfold rho
  have h1 : atEach frame (atEach relay (atEach twice ψ)) = atEach twice (atEach frame (atEach relay ψ)) := by
    funext p; simp only [atEach]; rw [relay_twice, frame_twice]
  have h2 : ∀ φ : V3 → Num4, swapF (atEach twice φ) = atEach twice (swapF φ) := fun φ => rfl
  have h3 : ∀ (g : V3 → ZMod 4) (φ : V3 → Num4), turnAtEach g (atEach twice φ) = atEach twice (turnAtEach g φ) := by
    intro g φ; funext p; simp only [turnAtEach, atEach]; rw [iPow_comm twice twice_iTurn]
  rw [h1, h2, h3, tick_twice, mirF_twice]

theorem rho_twice_iterate (m : ℕ) : ∀ ψ : V3 → Num4, rho (atEach (twice^[m]) ψ) = atEach (twice^[m]) (rho ψ) := by
  induction m with
  | zero => intro ψ; rfl
  | succ m ih =>
    intro ψ
    have e : ∀ φ : V3 → Num4, atEach (twice^[m + 1]) φ = atEach (twice^[m]) (atEach twice φ) := by
      intro φ; funext p; simp only [atEach, Function.iterate_succ_apply]
    rw [e, ih, rho_twice, e]

/-! ### The tube form's pieces -/

theorem tubeLinks_eq : APFOne.TheHandOfAPlace.tubeLinks = APFOne.TubeForm.tubeFormLinks := rfl

theorem negL_tube : APFOne.TheHandOfAPlace.negL APFOne.TubeForm.tubeFormLinks = negTube := rfl

theorem moveless_ticks (ks : List (Fin 3)) :
    APFOne.TheHandOfAPlace.Moveless (ks.map APFOne.AWaysCarrying.WorldStep.tick) := by
  intro st hst
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hst
  exact Or.inr ⟨k, rfl⟩

/-- The mirror carries a run through the tube form turned over to a run through the tube form. -/
theorem mirror_of_a_round_through_the_tube_form_turned_over (Z : V3 → Num4) :
    APFOne.TheHandOfAPlace.mirF 0 (runTicks negTube roundList Z) =
      runTicks APFOne.TubeForm.tubeFormLinks roundList (APFOne.TheHandOfAPlace.mirF 3 Z) := by
  rw [runTicks_is_the_worlds_run, runTicks_is_the_worlds_run]
  have h := APFOne.TheHandOfAPlace.run_mirF APFOne.TubeForm.tubeFormLinks
    (roundList.map APFOne.AWaysCarrying.WorldStep.tick) (moveless_ticks _) 3 Z
  rw [negL_tube] at h
  rw [h]
  rfl

/-- Exchanging the first two axes and turning each place back carries a run through the tube form to the run
through the tube form turned over along the exchanged axes. -/
theorem sigma_carries_runs (ks : List (Fin 3)) (X : V3 → Num4) :
    turnAtEach (fun p => -tubeTurn p) (swapF (runTicks APFOne.TubeForm.tubeFormLinks ks X)) =
      runTicks negTube (ks.map swapAxis) (turnAtEach (fun p => -tubeTurn p) (swapF X)) := by
  have h := exchanging_two_axes_and_turning_each_place_carries_the_tube_forms_runs_to_the_tube_form_turned_over ks
    (turnAtEach (fun p => -tubeTurn p) (swapF X))
  have hx : swapF (turnAtEach tubeTurn (turnAtEach (fun p => -tubeTurn p) (swapF X))) = X := by
    funext p
    simp only [swapF, turnAtEach]
    rw [iPow_iPow, add_neg_cancel, iPow_zero]
    rfl
  rw [hx] at h
  rw [h, turnAtEach_cancel]

theorem the_third_tick_carries_the_shifted_round (M : Fin 3 → V3 → ZMod 4) (W : V3 → Num4) :
    tickThrough 2 (M 2) (runTicks M [2, 0, 1] W) = runTicks M roundList (tickThrough 2 (M 2) W) := by
  show tickThrough 2 (M 2) (runTicks M [0, 1] (tickThrough 2 (M 2) W)) = _
  have := runTicks_append M [0, 1] [2] (tickThrough 2 (M 2) W)
  rw [show ([0, 1] : List (Fin 3)) ++ [2] = roundList from rfl] at this
  rw [this]
  rfl

/-! ### 3. to 5. Time reversal under the tube form -/

theorem iTurn_iterate_eq (ψ : V3 → Num4) : atEach (iTurn^[3]) ψ = atEach (iPow 3) ψ := rfl

theorem atEach_iPow_comp (a b : ZMod 4) (ψ : V3 → Num4) :
    atEach (iPow a) (atEach (iPow b) ψ) = atEach (iPow (a + b)) ψ := by
  funext p; simp only [atEach]; rw [iPow_iPow]

theorem tick_iPow (k : Fin 3) (lnk : V3 → ZMod 4) (n : ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (atEach (iPow n) ψ) = atEach (iPow n) (tickThrough k lnk ψ) :=
  the_common_quarter_turn_needs_no_change_of_links k n lnk ψ

theorem the_reversal_map_carries_a_round_to_its_undoing (ψ : V3 → Num4) :
    runTicks APFOne.TubeForm.tubeFormLinks roundList (rho ψ) =
      rho (walkBack APFOne.TubeForm.tubeFormLinks roundList ψ) := by
  set T := APFOne.TubeForm.tubeFormLinks with hT
  set Phi : (V3 → Num4) → V3 → Num4 := fun φ => atEach frame (atEach relay φ) with hPhi
  set sig : (V3 → Num4) → V3 → Num4 := fun φ => turnAtEach (fun p => -tubeTurn p) (swapF φ) with hsig
  have hPP : ∀ φ, Phi (Phi φ) = atEach twice φ := by
    intro φ; funext p; simp only [hPhi, atEach]; exact the_frame_taken_twice_is_twice_the_number (φ p)
  have hW : atEach twice (walkBack T roundList ψ) = atEach (iPow 3) (Phi (runTicks T [2, 1, 0] (Phi ψ))) := by
    rw [← walkBack_twice, ← hPP ψ, undoing_a_run_reverses_its_axes_through_the_same_links]
    rfl
  have hrho : ∀ φ, rho φ = APFOne.TheHandOfAPlace.mirF 0 (tickThrough 2 (negTube 2) (sig (Phi φ))) := fun φ => rfl
  have hPhiI : ∀ (n : ZMod 4) φ, Phi (atEach (iPow n) φ) = atEach (iPow n) (Phi φ) := by
    intro n φ; funext p; simp only [hPhi, atEach]
    rw [relay_iPow, iPow_comm frame frame_iTurn]
  have hsigI : ∀ (n : ZMod 4) φ, sig (atEach (iPow n) φ) = atEach (iPow n) (sig φ) := by
    intro n φ; funext p; simp only [hsig, turnAtEach, swapF, atEach]; rw [iPow_iPow, iPow_iPow, add_comm]
  have hsigT : ∀ φ, sig (atEach twice φ) = atEach twice (sig φ) := by
    intro φ; funext p; simp only [hsig, turnAtEach, swapF, atEach]; rw [iPow_comm twice twice_iTurn]
  have hmirI : ∀ (n : ZMod 4) φ, APFOne.TheHandOfAPlace.mirF 0 (atEach (iPow n) φ) =
      atEach (iPow (-n)) (APFOne.TheHandOfAPlace.mirF 0 φ) := by
    intro n φ; funext p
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
  set Y := runTicks T [2, 1, 0] (Phi ψ) with hY
  have hs : sig Y = runTicks negTube [2, 0, 1] (sig (Phi ψ)) := by
    have hm : ([2, 1, 0] : List (Fin 3)).map swapAxis = [2, 0, 1] := rfl
    have := sigma_carries_runs [2, 1, 0] (Phi ψ)
    rw [hm] at this
    rw [hY]
    exact this
  have s3 : rho (atEach (iPow 3) (Phi Y)) = atEach (iPow (-3)) (rho (Phi Y)) := by
    rw [hrho, hrho, hPhiI, hsigI, tick_iPow, hmirI]
  have s4 : rho (Phi Y) = atEach twice (APFOne.TheHandOfAPlace.mirF 0 (tickThrough 2 (negTube 2) (sig Y))) := by
    rw [hrho, hPP, hsigT, tick_twice, mirF_twice]
  have s5 : APFOne.TheHandOfAPlace.mirF 0 (tickThrough 2 (negTube 2) (sig Y)) =
      atEach (iPow 3) (runTicks T roundList (rho ψ)) := by
    rw [hs, the_third_tick_carries_the_shifted_round negTube, mirror_of_a_round_through_the_tube_form_turned_over,
      mirF_shift 3, runTicks_atEach (iPow 3) (fun k lnk φ => tick_iPow k lnk 3 φ)]
    rfl
  have key : atEach twice (rho (walkBack T roundList ψ)) = atEach twice (runTicks T roundList (rho ψ)) := by
    rw [← rho_twice, hW, s3, s4, s5]
    funext p
    simp only [atEach]
    rw [← iPow_comm twice twice_iTurn, iPow_iPow, show (-3 + 3 : ZMod 4) = 0 from by decide, iPow_zero]
  funext p
  exact (twice_injective (congrFun key p)).symm

theorem rounds_run_forward_on_the_reversed_field_are_the_reversed_field_of_the_rounds_walked_back (n : ℕ) :
    ∀ ψ : V3 → Num4, runRounds APFOne.TubeForm.tubeFormLinks n (rho ψ) =
      rho (walkBackRounds APFOne.TubeForm.tubeFormLinks n ψ) := by
  induction n with
  | zero => intro ψ; rfl
  | succ n ih =>
    intro ψ
    show (runTicks _ roundList)^[n + 1] (rho ψ) = rho ((walkBack _ roundList)^[n + 1] ψ)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      the_reversal_map_carries_a_round_to_its_undoing]
    exact ih _

theorem rounds_walked_back_after_the_rounds (L : Fin 3 → V3 → ZMod 4) (n : ℕ) :
    ∀ ψ : V3 → Num4, walkBackRounds L n (runRounds L n ψ) = atEach (twice^[3 * n]) ψ := by
  induction n with
  | zero => intro ψ; rfl
  | succ n ih =>
    intro ψ
    show (walkBack L roundList)^[n + 1] ((runTicks L roundList)^[n + 1] ψ) = _
    rw [Function.iterate_succ_apply' (walkBack L roundList), Function.iterate_succ_apply (runTicks L roundList)]
    have := ih (runTicks L roundList ψ)
    simp only [walkBackRounds, runRounds] at this
    rw [this, walkBack_twice_iterate, a_run_walked_back_after_the_run_is_the_field_doubled]
    funext p
    simp only [atEach, roundList, List.length_cons, List.length_nil]
    rw [← Function.iterate_add_apply]
    congr 1

theorem the_echo_under_the_tube_form (n : ℕ) (ψ : V3 → Num4) :
    runRounds APFOne.TubeForm.tubeFormLinks n (rho (runRounds APFOne.TubeForm.tubeFormLinks n ψ)) =
      atEach (twice^[3 * n]) (rho ψ) := by
  rw [rounds_run_forward_on_the_reversed_field_are_the_reversed_field_of_the_rounds_walked_back,
    rounds_walked_back_after_the_rounds, rho_twice_iterate]

/-! ### 6. The local echo -/

theorem the_local_echo (L : Fin 3 → V3 → ZMod 4) (n r : ℕ) (ψ : V3 → Num4) (hψ : HeldIn ψ r)
    (hL : AgreeIn L APFOne.TubeForm.tubeFormLinks (r + 6 * n + 1)) :
    runRounds L n (rho (runRounds L n ψ)) = atEach (twice^[3 * n]) (rho ψ) := by
  obtain ⟨e1, h1⟩ := rounds_read_only_links_in_their_reach L APFOne.TubeForm.tubeFormLinks n r ψ hψ
    (agree_mono (by omega) hL)
  have h2 := the_reversal_map_keeps_a_field_near_the_origin _ _ h1
  rw [e1] at h2 ⊢
  obtain ⟨e2, _⟩ := rounds_read_only_links_in_their_reach L APFOne.TubeForm.tubeFormLinks n (r + 3 * n + 1) _ h2
    (agree_mono (by omega) hL)
  rw [e2, the_echo_under_the_tube_form]

/-! ### 7. With no links -/

theorem with_no_links_the_reversal_needs_no_mirror (ψ : V3 → Num4) :
    atEach (iPow 3) (runTicks (fun _ _ => 0) roundList (rhoFlat ψ)) =
      rhoFlat (walkBack (fun _ _ => 0) roundList ψ) := by
  set Z : Fin 3 → V3 → ZMod 4 := fun _ _ => 0 with hZ
  set Phi : (V3 → Num4) → V3 → Num4 := fun φ => atEach frame (atEach relay φ) with hPhi
  have hPP : ∀ φ, Phi (Phi φ) = atEach twice φ := by
    intro φ; funext p; simp only [hPhi, atEach]; exact the_frame_taken_twice_is_twice_the_number (φ p)
  have hW : atEach twice (walkBack Z roundList ψ) = atEach (iPow 3) (Phi (runTicks Z [2, 1, 0] (Phi ψ))) := by
    rw [← walkBack_twice, ← hPP ψ, undoing_a_run_reverses_its_axes_through_the_same_links]
    rfl
  have hPhiI : ∀ (n : ZMod 4) φ, Phi (atEach (iPow n) φ) = atEach (iPow n) (Phi φ) := by
    intro n φ; funext p; simp only [hPhi, atEach]
    rw [relay_iPow, iPow_comm frame frame_iTurn]
  have hPhiT : ∀ φ, Phi (atEach twice φ) = atEach twice (Phi φ) := by
    intro φ; funext p; simp only [hPhi, atEach]; rw [relay_twice, frame_twice]
  have hflat : ∀ φ, rhoFlat φ = tickThrough 2 (Z 2) (swapF (Phi φ)) := fun φ => rfl
  have hR : ∀ φ, rhoFlat (atEach twice φ) = atEach twice (rhoFlat φ) := by
    intro φ
    rw [hflat, hflat, hPhiT, show swapF (atEach twice (Phi φ)) = atEach twice (swapF (Phi φ)) from rfl, tick_twice]
  set Y := runTicks Z [2, 1, 0] (Phi ψ) with hY
  have hsw : swapF Y = runTicks Z [2, 0, 1] (swapF (Phi ψ)) := by
    have hm : ([2, 1, 0] : List (Fin 3)).map swapAxis = [2, 0, 1] := rfl
    have := exchanging_two_axes_carries_a_run Z [2, 1, 0] (Phi ψ)
    have hZs : swapL Z = Z := rfl
    rw [hZs, hm] at this
    rw [hY]
    exact this
  have s3 : rhoFlat (atEach (iPow 3) (Phi Y)) = atEach (iPow 3) (rhoFlat (Phi Y)) := by
    rw [hflat, hflat, hPhiI, show swapF (atEach (iPow 3) (Phi (Phi Y))) = atEach (iPow 3) (swapF (Phi (Phi Y)))
      from rfl, tick_iPow]
  have s4 : rhoFlat (Phi Y) = atEach twice (runTicks Z roundList (rhoFlat ψ)) := by
    rw [hflat, hPP, show swapF (atEach twice Y) = atEach twice (swapF Y) from rfl, tick_twice, hsw,
      the_third_tick_carries_the_shifted_round Z]
    rfl
  have key : atEach twice (rhoFlat (walkBack Z roundList ψ)) =
      atEach twice (atEach (iPow 3) (runTicks Z roundList (rhoFlat ψ))) := by
    rw [← hR, hW, s3, s4]
    funext p
    simp only [atEach]
    rw [iPow_comm twice twice_iTurn]
  funext p
  exact (twice_injective (congrFun key p)).symm

end APFSib.Undoing
