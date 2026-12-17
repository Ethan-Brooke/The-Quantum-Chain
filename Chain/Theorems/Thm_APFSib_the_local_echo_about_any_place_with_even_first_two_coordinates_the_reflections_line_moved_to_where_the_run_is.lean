/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_local_echo_about_any_place_with_even_first_two_coordinates_the_reflections_line_moved_to_where_the_run_is
title: The local echo about any place whose first two coordinates are even: the reflection's line moved to where
 the run is
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:48 and 13:53 Pacific (see the definition files). Builds on this packet's
 local reversal file and on row 497 (run_shift, a run read from moved places).
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. c is a place whose first two coordinates are even.
 1. Reading from places moved by c and then by its reflection through the origin gives the field back, and the
    other way round.
 2. Rounds read from places moved by c are the rounds through the links read from moved places.
 3. The tube form read from places moved by c is the tube form with each place turned by gaugeAt c.
 4. So links that agree with the tube form in the ball about c, read from moved places and turned back by
    gaugeAt c, agree with the tube form in the ball about the origin.
 5. The local echo about c: for any links L and any field held in the ball of radius r about c, if L is the
    tube form in the ball of radius r + 6n + 1 about c, then n rounds, the reversal map with its line through c,
    and n rounds again give the reversed start, doubled 3n times.
note: What it shows. The reflection's line can be put through any place with even first two coordinates; only
 the links near the process matter. With the packet's other files: undoing turns no link over; under the tube form
 the world's reversal needs the mirror and the reflection; and it is exact wherever the links in reach are the
 tube form. What it does not show: that the line can be put through a place with an odd coordinate (the tube
 form's cells are two by two); that other objects' links break the reflection (numerically, they do: item 5 of
 checks/numerics.out); anything about makings. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheReversalMapAboutAPlaceAFieldAndLinksReadFromMovedPlacesHeldAndAgreeingNearItAndTheTurnThatMovesTheTubeForm
import Theorems.Thm_APFSib_local_reversal_under_the_tube_form_a_run_held_near_the_origin_is_undone_exactly_by_the_reversal_map_wherever_the_links_in_its_reach_are_the_tube_form

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-! ### 1. Moving and moving back -/

theorem shiftV_negV (x c : V3) :
    APFOne.TheHandOfAPlace.shiftV (APFOne.TheHandOfAPlace.shiftV x (negV c)) c = x := by
  simp only [APFOne.TheHandOfAPlace.shiftV, negV]; ext <;> simp

theorem shiftV_negV' (x c : V3) :
    APFOne.TheHandOfAPlace.shiftV (APFOne.TheHandOfAPlace.shiftV x c) (negV c) = x := by
  simp only [APFOne.TheHandOfAPlace.shiftV, negV]; ext <;> simp

theorem moving_and_moving_back (c : V3) (ψ : V3 → Num4) :
    moveF (negV c) (moveF c ψ) = ψ ∧ moveF c (moveF (negV c) ψ) = ψ := by
  constructor
  · funext x; simp only [moveF]; rw [shiftV_negV]
  · funext x; simp only [moveF]; rw [shiftV_negV']

theorem turnAtEach_cancel' (g : V3 → ZMod 4) (ψ : V3 → Num4) :
    turnAtEach g (turnAtEach (fun p => -g p) ψ) = ψ := by
  funext p; simp only [turnAtEach]; rw [iPow_iPow, add_neg_cancel, iPow_zero]

/-! ### 2. Rounds read from moved places -/

theorem a_run_read_from_moved_places (L : Fin 3 → V3 → ZMod 4) (c : V3) (ks : List (Fin 3)) (ψ : V3 → Num4) :
    moveF c (runTicks L ks ψ) = runTicks (APFOne.TheHandOfAPlace.pullL c L) ks (moveF c ψ) := by
  rw [runTicks_is_the_worlds_run, runTicks_is_the_worlds_run]
  exact APFOne.TheHandOfAPlace.run_shift L c _ (moveless_ticks ks) ψ

theorem rounds_read_from_moved_places (L : Fin 3 → V3 → ZMod 4) (c : V3) (n : ℕ) :
    ∀ ψ : V3 → Num4, moveF c (runRounds L n ψ) = runRounds (APFOne.TheHandOfAPlace.pullL c L) n (moveF c ψ) := by
  induction n with
  | zero => intro ψ; rfl
  | succ n ih =>
    intro ψ
    show moveF c ((runTicks L roundList)^[n + 1] ψ) =
      (runTicks (APFOne.TheHandOfAPlace.pullL c L) roundList)^[n + 1] (moveF c ψ)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← a_run_read_from_moved_places]
    exact ih _

theorem turned_rounds (g : V3 → ZMod 4) (M : Fin 3 → V3 → ZMod 4) (n : ℕ) :
    ∀ φ : V3 → Num4, turnAtEach g (runRounds M n φ) =
      runRounds (fun k => turnLinks k g (M k)) n (turnAtEach g φ) := by
  induction n with
  | zero => intro φ; rfl
  | succ n ih =>
    intro φ
    show turnAtEach g ((runTicks M roundList)^[n + 1] φ) =
      (runTicks (fun k => turnLinks k g (M k)) roundList)^[n + 1] (turnAtEach g φ)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, turned_links_carry_a_run]
    exact ih _

/-! ### 3. and 4. The tube form read from moved places -/

theorem the_tube_form_read_from_places_moved_by_an_even_place (c : V3) (hc : c.x % 2 = 0 ∧ c.y % 2 = 0) :
    APFOne.TheHandOfAPlace.pullL c APFOne.TubeForm.tubeFormLinks =
      fun k => turnLinks k (gaugeAt c) (APFOne.TubeForm.tubeFormLinks k) := by
  funext k p
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp only [APFOne.TheHandOfAPlace.pullL, APFOne.TubeForm.tubeFormLinks, turnLinks, gaugeAt, ahead,
      APFOne.TheHandOfAPlace.shiftV]
    simp
  · simp only [APFOne.TheHandOfAPlace.pullL, APFOne.TubeForm.tubeFormLinks, turnLinks, gaugeAt, ahead,
      APFOne.TheHandOfAPlace.shiftV]
    have hx : (p.x + c.x + 1) / 2 = (p.x + 1) / 2 + c.x / 2 := by omega
    by_cases hp : p.y % 2 = 0
    · have hp' : (p.y + c.y) % 2 = 0 := by omega
      have h2 : (p.y + 1 + 1) / 2 = (p.y + 1) / 2 + 1 := by omega
      simp [hp, hp', hx, h2]
      ring
    · have hp' : ¬ (p.y + c.y) % 2 = 0 := by omega
      have h2 : (p.y + 1 + 1) / 2 = (p.y + 1) / 2 := by omega
      simp [hp, hp', h2]
  · simp only [APFOne.TheHandOfAPlace.pullL, APFOne.TubeForm.tubeFormLinks, turnLinks, gaugeAt, ahead,
      APFOne.TheHandOfAPlace.shiftV]
    simp
  · omega

theorem links_agreeing_near_a_place_turned_back_agree_near_the_origin (c : V3) (hc : c.x % 2 = 0 ∧ c.y % 2 = 0)
    (L : Fin 3 → V3 → ZMod 4) (R : ℕ) (hL : AgreeNear c L APFOne.TubeForm.tubeFormLinks R) :
    AgreeIn (fun k => turnLinks k (fun p => -gaugeAt c p) (APFOne.TheHandOfAPlace.pullL c L k))
      APFOne.TubeForm.tubeFormLinks R := by
  intro k p hp
  have h := hL k p hp
  rw [the_tube_form_read_from_places_moved_by_an_even_place c hc] at h
  simp only [turnLinks] at h ⊢
  rw [h]
  ring

/-! ### 5. The local echo about a place -/

theorem twice_iterate_iTurn (m : ℕ) (q : Num4) : twice^[m] (iTurn q) = iTurn (twice^[m] q) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, twice_iTurn]

theorem the_local_echo_about_a_place (c : V3) (hc : c.x % 2 = 0 ∧ c.y % 2 = 0) (L : Fin 3 → V3 → ZMod 4)
    (n r : ℕ) (ψ : V3 → Num4) (hψ : HeldNear c ψ r)
    (hL : AgreeNear c L APFOne.TubeForm.tubeFormLinks (r + 6 * n + 1)) :
    runRounds L n (rhoAt c (runRounds L n ψ)) = atEach (twice^[3 * n]) (rhoAt c ψ) := by
  set g := gaugeAt c with hg
  set L₂ : Fin 3 → V3 → ZMod 4 :=
    fun k => turnLinks k (fun p => -g p) (APFOne.TheHandOfAPlace.pullL c L k) with hL₂
  set E : (V3 → Num4) → V3 → Num4 := fun φ => turnAtEach (fun p => -g p) (moveF c φ) with hE
  have hErun : ∀ φ, E (runRounds L n φ) = runRounds L₂ n (E φ) := by
    intro φ
    simp only [hE]
    rw [rounds_read_from_moved_places, turned_rounds]
  have hErho : ∀ Y, E (rhoAt c Y) = rho (E Y) := by
    intro Y
    simp only [hE, rhoAt]
    rw [(moving_and_moving_back c _).2, turnAtEach_cancel]
  have hEtw : ∀ (m : ℕ) φ, E (atEach (twice^[m]) φ) = atEach (twice^[m]) (E φ) := by
    intro m φ
    funext p
    simp only [hE, turnAtEach, moveF, atEach]
    exact (iPow_comm (twice^[m]) (twice_iterate_iTurn m) _ _).symm
  have hEinj : ∀ φ φ', E φ = E φ' → φ = φ' := by
    intro φ φ' h
    have h' : moveF (negV c) (turnAtEach g (E φ)) = moveF (negV c) (turnAtEach g (E φ')) := by rw [h]
    simp only [hE, turnAtEach_cancel'] at h'
    rw [(moving_and_moving_back c φ).1, (moving_and_moving_back c φ').1] at h'
    exact h'
  have hheld : HeldIn (E ψ) r := held_turnAtEach _ _ r hψ
  have hagree : AgreeIn L₂ APFOne.TubeForm.tubeFormLinks (r + 6 * n + 1) :=
    links_agreeing_near_a_place_turned_back_agree_near_the_origin c hc L _ hL
  apply hEinj
  rw [hErun, hErho, hErun, the_local_echo L₂ n r (E ψ) hheld hagree, hEtw, hErho]

end APFSib.Undoing
