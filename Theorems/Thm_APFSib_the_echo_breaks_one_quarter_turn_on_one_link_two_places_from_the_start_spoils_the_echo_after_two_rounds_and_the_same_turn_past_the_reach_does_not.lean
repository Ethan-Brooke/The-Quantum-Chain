/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_echo_breaks_one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds_and_the_same_turn_past_the_reach_does_not
title: The echo breaks: one quarter turn on one link two places from the start spoils the echo after two rounds,
 and the same turn past the reach does not
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 13:48 and 14:25 Pacific (see the definition file). Builds on this packet's
 local echo (the_local_echo, in the local-reversal theorem file).
status: PROVED from the definitions named; no input is used. The four values of the echo are reckoned by the
 kernel (decide +kernel: the kernel reduces the run exactly over whole numbers; no compiled evaluation). Research,
 under record 196.
statement: in words. The seed is the unit at the origin. The nudged tube form has one extra quarter turn on the
 link along the first axis from the place (1, 0, 1) to the place (2, 0, 1), and is the tube form everywhere else.
 1. The seed is held in the ball of radius nought. The nudged tube form is the tube form off its one link.
 2. The count around a square is the same through links changed by a turn at each place. A nudge adds one quarter
    turn to the count around the square at its link (on its axis and any other). So a nudge is no change of
    frame: no turn at each place carries the tube form to the nudged tube form.
 3. Both ends of the nudged link are two places or more from the start, and the link lies in the reach of two
    rounds (the ball of radius 13).
 4. After two rounds forward, the reversal map, and two rounds forward, through the nudged tube form, the field
    at the place just below the origin, (0, 0, -1), is ⟨0, 0, 8, 120⟩, where the exact echo is ⟨0, 0, 0, 128⟩;
    and at the place just above it, (0, 0, 1), it is ⟨-8, -8, -8, 8⟩, where the exact echo is nought.
 5. So the echo fails through the nudged tube form. There are links that differ from the tube form at one link
    only, two places from the start, that are no change of frame of it, and through which the echo of the seed
    fails after two rounds. The local echo's agreement cannot be dropped.
 6. A nudge anywhere past the reach leaves the echo exact: for any axis and any place outside the ball of radius
    r + 6n + 1, the echo of any field held in the ball of radius r through the nudged tube form is exact. In
    particular the same quarter turn moved twelve places along the first axis, to the link at (13, 0, 1),
    fourteen places from the start, leaves the two-round echo of the seed exact.
note: What it shows. The author's reading at 13:48, that the reflection breaks down when other continuation
 profiles interfere, is witnessed in its least form: one quarter turn on one link, standing for another object's
 links near the run, spoils the reversal, and the same turn farther off does not. The exact echo's loss here is
 small (8 of 128 on one part below the origin, 8 on each part above it) and grows with rounds in the numerics
 (checks/numerics.out, items 5 and 6). What it does not show: that every nudge near a run spoils its echo (in the
 numerics, at two rounds, 26 of the 54 single-link nudges two places from the start spoil the seed's echo and 28
 do not); that no reversal map at all undoes runs through the nudged links (only the tube form's own map fails);
 anything at scale, with many objects; anything about makings. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEchoBrokenASeedAtTheOriginTheTubeFormWithOneLinkNudgedByAQuarterTurnAndTheCountAroundASquare
import Theorems.Thm_APFSib_local_reversal_under_the_tube_form_a_run_held_near_the_origin_is_undone_exactly_by_the_reversal_map_wherever_the_links_in_its_reach_are_the_tube_form

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

/-- 1. The seed is held in the ball of radius nought. -/
theorem the_seed_is_held_at_the_origin : HeldIn seedAtOrigin 0 := by
  intro p hp
  unfold seedAtOrigin
  rw [if_neg]
  rintro ⟨hx, hy, hz⟩
  exact hp (by simp [ball, hx, hy, hz])

/-- 1. Off its one link the nudged tube form is the tube form. -/
theorem the_nudged_tube_form_is_the_tube_form_off_its_link (k0 : Fin 3) (c : V3) (k : Fin 3) (p : V3)
    (h : ¬ (k = k0 ∧ p = c)) : nudgedTube k0 c k p = APFOne.TubeForm.tubeFormLinks k p := by
  unfold nudgedTube
  rw [if_neg, add_zero]
  rintro ⟨hk, hx, hy, hz⟩
  exact h ⟨hk, V3.ext hx hy hz⟩

/-- 1. On its link the nudged tube form is the tube form turned one quarter more. -/
theorem the_nudged_tube_form_on_its_link (k0 : Fin 3) (c : V3) :
    nudgedTube k0 c k0 c = APFOne.TubeForm.tubeFormLinks k0 c + 1 := by
  simp [nudgedTube]

/-- Two steps along two axes, in either order, reach one place. -/
theorem ahead_comm_ahead (j k : Fin 3) (p : V3) : ahead j (ahead k p) = ahead k (ahead j p) := by
  fin_cases j <;> fin_cases k <;> simp [ahead]

/-- 2. A turn at each place leaves the count around every square. -/
theorem a_change_of_frame_leaves_every_square (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) (j k : Fin 3)
    (p : V3) : squareCount (fun i => turnLinks i g (L i)) j k p = squareCount L j k p := by
  simp only [squareCount, turnLinks]
  rw [ahead_comm_ahead j k p]
  ring

/-- 2. A nudge adds one quarter turn to the count around the square at its link. -/
theorem the_nudge_turns_the_square_at_its_link (k0 j : Fin 3) (hj : j ≠ k0) (c : V3) :
    squareCount (nudgedTube k0 c) k0 j c = squareCount APFOne.TubeForm.tubeFormLinks k0 j c + 1 := by
  have h1 := the_nudged_tube_form_on_its_link k0 c
  have h2 : ∀ p, nudgedTube k0 c j p = APFOne.TubeForm.tubeFormLinks j p := fun p =>
    the_nudged_tube_form_is_the_tube_form_off_its_link k0 c j p (fun h => hj h.1)
  have h3 : nudgedTube k0 c k0 (ahead j c) = APFOne.TubeForm.tubeFormLinks k0 (ahead j c) := by
    apply the_nudged_tube_form_is_the_tube_form_off_its_link
    rintro ⟨-, h⟩
    have hx := congrArg V3.x h
    have hy := congrArg V3.y h
    have hz := congrArg V3.z h
    fin_cases j <;> simp [ahead] at hx hy hz
  simp only [squareCount, h1, h2, h3]
  ring

/-- 2. So a nudge is no change of frame of the tube form. -/
theorem a_nudge_is_no_change_of_frame (k0 : Fin 3) (c : V3) :
    ¬ ∃ g : V3 → ZMod 4, ∀ k p,
      nudgedTube k0 c k p = turnLinks k g (APFOne.TubeForm.tubeFormLinks k) p := by
  rintro ⟨g, hg⟩
  have hL : nudgedTube k0 c = fun i => turnLinks i g (APFOne.TubeForm.tubeFormLinks i) :=
    funext fun k => funext fun p => hg k p
  have hj : k0 + 1 ≠ k0 := by fin_cases k0 <;> decide
  have h := the_nudge_turns_the_square_at_its_link k0 (k0 + 1) hj c
  rw [hL, a_change_of_frame_leaves_every_square] at h
  have h1 : (1 : ZMod 4) = 0 := by linear_combination (-1 : ZMod 4) * h
  exact absurd h1 (by decide)

/-- 3. Both ends of the nudged link are two places or more from the start. -/
theorem the_nudged_link_is_two_places_or_more_from_the_start :
    ¬ ball 1 ⟨1, 0, 1⟩ ∧ ¬ ball 1 (ahead 0 ⟨1, 0, 1⟩) := by
  refine ⟨?_, ?_⟩ <;> simp [ball, ahead]

/-- 3. The nudged link lies in the reach of two rounds of the seed. -/
theorem the_nudged_link_lies_in_the_reach_of_two_rounds : ball (0 + 6 * 2 + 1) ⟨1, 0, 1⟩ := by
  simp [ball]

/-- 4. Through the nudged tube form, the echo just below the origin. -/
theorem the_echo_through_the_nudge_just_below_the_origin :
    runRounds (nudgedTube 0 ⟨1, 0, 1⟩) 2 (rho (runRounds (nudgedTube 0 ⟨1, 0, 1⟩) 2 seedAtOrigin))
      ⟨0, 0, -1⟩ = ⟨0, 0, 8, 120⟩ := by
  ext <;> decide +kernel

/-- 4. Through the nudged tube form, the echo just above the origin. -/
theorem the_echo_through_the_nudge_just_above_the_origin :
    runRounds (nudgedTube 0 ⟨1, 0, 1⟩) 2 (rho (runRounds (nudgedTube 0 ⟨1, 0, 1⟩) 2 seedAtOrigin))
      ⟨0, 0, 1⟩ = ⟨-8, -8, -8, 8⟩ := by
  ext <;> decide +kernel

/-- 4. The exact echo just below the origin. -/
theorem the_exact_echo_just_below_the_origin :
    atEach (twice^[3 * 2]) (rho seedAtOrigin) ⟨0, 0, -1⟩ = ⟨0, 0, 0, 128⟩ := by
  ext <;> decide +kernel

/-- 4. The exact echo just above the origin. -/
theorem the_exact_echo_just_above_the_origin :
    atEach (twice^[3 * 2]) (rho seedAtOrigin) ⟨0, 0, 1⟩ = ⟨0, 0, 0, 0⟩ := by
  ext <;> decide +kernel

/-- 5. One quarter turn on one link two places from the start spoils the echo after two rounds. -/
theorem one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds :
    runRounds (nudgedTube 0 ⟨1, 0, 1⟩) 2 (rho (runRounds (nudgedTube 0 ⟨1, 0, 1⟩) 2 seedAtOrigin)) ≠
      atEach (twice^[3 * 2]) (rho seedAtOrigin) := by
  intro h
  have h' := congrFun h ⟨0, 0, 1⟩
  rw [the_echo_through_the_nudge_just_above_the_origin, the_exact_echo_just_above_the_origin] at h'
  have := congrArg Num4.r h'
  norm_num at this

/-- 5. Links that differ from the tube form at one link only, two places from the start, and are no change of
frame of it, through which the echo of the seed fails after two rounds. -/
theorem links_that_differ_from_the_tube_form_at_one_link_two_places_from_the_start_spoil_the_echo :
    ∃ L : Fin 3 → V3 → ZMod 4,
      (∀ k p, ¬ (k = 0 ∧ p = ⟨1, 0, 1⟩) → L k p = APFOne.TubeForm.tubeFormLinks k p) ∧
      ¬ ball 1 ⟨1, 0, 1⟩ ∧ ¬ ball 1 (ahead 0 ⟨1, 0, 1⟩) ∧
      (¬ ∃ g : V3 → ZMod 4, ∀ k p, L k p = turnLinks k g (APFOne.TubeForm.tubeFormLinks k) p) ∧
      runRounds L 2 (rho (runRounds L 2 seedAtOrigin)) ≠ atEach (twice^[3 * 2]) (rho seedAtOrigin) :=
  ⟨nudgedTube 0 ⟨1, 0, 1⟩, the_nudged_tube_form_is_the_tube_form_off_its_link 0 ⟨1, 0, 1⟩,
    the_nudged_link_is_two_places_or_more_from_the_start.1,
    the_nudged_link_is_two_places_or_more_from_the_start.2,
    a_nudge_is_no_change_of_frame 0 ⟨1, 0, 1⟩,
    one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds⟩

/-- 5. The local echo's agreement cannot be dropped. -/
theorem the_local_echo_needs_its_agreement :
    ¬ ∀ (L : Fin 3 → V3 → ZMod 4) (n r : ℕ) (ψ : V3 → Num4), HeldIn ψ r →
      runRounds L n (rho (runRounds L n ψ)) = atEach (twice^[3 * n]) (rho ψ) := fun h =>
  one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds
    (h _ 2 0 _ the_seed_is_held_at_the_origin)

/-- 6. A nudge past the reach leaves the echo exact. -/
theorem a_nudge_past_the_reach_leaves_the_echo_exact (k0 : Fin 3) (c : V3) (n r : ℕ) (ψ : V3 → Num4)
    (hψ : HeldIn ψ r) (hc : ¬ ball (r + 6 * n + 1) c) :
    runRounds (nudgedTube k0 c) n (rho (runRounds (nudgedTube k0 c) n ψ)) =
      atEach (twice^[3 * n]) (rho ψ) := by
  apply the_local_echo _ n r ψ hψ
  intro k p hp
  apply the_nudged_tube_form_is_the_tube_form_off_its_link
  rintro ⟨-, rfl⟩
  exact hc hp

/-- 6. The same quarter turn fourteen places off leaves the two-round echo of the seed exact. -/
theorem the_same_quarter_turn_fourteen_places_off_leaves_the_echo_exact :
    runRounds (nudgedTube 0 ⟨13, 0, 1⟩) 2 (rho (runRounds (nudgedTube 0 ⟨13, 0, 1⟩) 2 seedAtOrigin)) =
      atEach (twice^[3 * 2]) (rho seedAtOrigin) :=
  a_nudge_past_the_reach_leaves_the_echo_exact 0 ⟨13, 0, 1⟩ 2 0 _ the_seed_is_held_at_the_origin
    (by simp [ball])

end APFSib.Undoing
