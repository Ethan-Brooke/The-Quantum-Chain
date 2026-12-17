/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_relay_walk_from_its_premises_entries_of_least_weight_rest_settling_no_drift_and_something_moving_give_the_relay_or_its_mirror_and_the_trees_shifts_up_to_the_hand
title: The relay walk from its premises: entries of least weight, rest settling, no drift and something moving give
 the relay or its mirror and the tree's shifts, up to the hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:44 Pacific: "Keep pushing, let's close the rest of this".
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. A Gaussian integer not nought has weight at least one. So a coin whose four entries are not nought and of the
    least weight is a coin of quarter turns (row 1646's weight-one lemma); every frame of the relay or its mirror is
    such a coin.
 2. The relay walk from its premises. Take a coin of Gaussian integers and a tick whose outputs move at most one
    place each way. Suppose (i) every entry is not nought and of the least weight, (ii) the rounds at rest settle to
    a limit that loses nothing (Sib 520), (iii) no drift, and (iv) something moves. Then the coin is a frame of the
    relay or of its mirror, the shifts are the tree's (+1, -1) or their reverse, the coin loses nothing, brings every
    still field to rest, doubles the weight, its two rounds are the knock, and the walk's three moments multiply to
    i or -i times the cube's cube: the hand, one bit.
 3. Conversely every frame of the relay or of its mirror, with the tree's shifts or their reverse, meets (i) to (iv).
 4. The tree's walk, the relay with the tree's shifts, meets (i) to (iv), and its hand is i.
 5. With the occupant's knock the hand is fixed: among the walks meeting (i) to (iv), the three moments multiply to
    i, the occupant's knock (record 200, installed at revision 2026-12-13.1), times the cube's cube exactly for a
    frame of the relay with the tree's shifts or a frame of its mirror with the reversed shifts.
note: What is left of the relay is (i) to (iv), and the reading that the walk's three maps multiply to the
 occupant's knock (pass 756: the hand is the knock's sense). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_the_hand_reversing_the_ticks_shifts_or_reading_the_axes_in_a_mirror_order_turns_the_knock_into_its_reverse_for_every_frame_of_the_relay_or_its_mirror
import Theorems.Thm_APFSib_the_relay_from_the_continuum_at_rest_a_coin_of_quarter_turns_whose_rounds_at_rest_settle_to_a_limit_that_loses_nothing_is_a_frame_of_the_relay_or_of_its_mirror
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFOne.Coins APFSib.RelayFromRest APFSib.RelayAtRestLimit APFSib.TickForm

namespace APFSib.RelayClosed

/-- 1. A Gaussian integer not nought has weight at least one. -/
theorem a_gaussian_integer_not_nought_has_weight_at_least_one (z : GI) (h : z ≠ gzero) : 1 ≤ gnorm z := by
  unfold gnorm
  by_contra hlt
  rw [not_le] at hlt
  have h0 : z.re * z.re + z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have a : z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have b : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  exact h (gi_eq_of_parts a b)

/-- 1. A coin whose entries are of the least weight is a coin of quarter turns. -/
theorem a_coin_whose_entries_are_of_the_least_weight_is_a_coin_of_quarter_turns (M : M2) (h : LeastEntries M) :
    ∃ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, M = coin e := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  obtain ⟨n1, e1⟩ := a_gaussian_integer_of_weight_one_is_a_quarter_turn M.a ha
  obtain ⟨n2, e2⟩ := a_gaussian_integer_of_weight_one_is_a_quarter_turn M.b hb
  obtain ⟨n3, e3⟩ := a_gaussian_integer_of_weight_one_is_a_quarter_turn M.c hc
  obtain ⟨n4, e4⟩ := a_gaussian_integer_of_weight_one_is_a_quarter_turn M.d hd
  exact ⟨(n1, n2, n3, n4), m2_eq_of_parts e1 e2 e3 e4⟩

/-- 1. Every frame of the relay or of its mirror has its entries of the least weight. -/
theorem every_frame_of_the_relay_or_its_mirror_has_entries_of_the_least_weight :
    ∀ u v n : Fin 4, LeastEntries (frame u v n relayM) ∧ LeastEntries (frame u v n mirrorM) := by
  intro u v n
  revert u v n
  unfold LeastEntries
  decide +kernel

/-- 2. The relay walk from its premises. -/
theorem the_relay_walk_from_its_premises (M : M2) (p q : Fin 3) (hq : LeastEntries M) (hr : SettlesAtRest M)
    (hd : NoDrift M (shiftOf p) (shiftOf q)) (hm : Moves M (shiftOf p) (shiftOf q)) :
    ((∃ u v n : Fin 4, M = frame u v n relayM) ∨ (∃ u v n : Fin 4, M = frame u v n mirrorM)) ∧
      ((p, q) = (2, 0) ∨ (p, q) = (0, 2)) ∧
      LosesNothing M ∧ ComesToRest M ∧ DoublesWeight M ∧ TwoRoundsAreTheKnock M ∧
      (mmul (momentS M (shiftOf p) (shiftOf q) 0)
          (mmul (momentS M (shiftOf p) (shiftOf q) 1) (momentS M (shiftOf p) (shiftOf q) 2)) =
          mscal ⟨0, 1⟩ (mpow (moment0 M) 3) ∨
        mmul (momentS M (shiftOf p) (shiftOf q) 0)
          (mmul (momentS M (shiftOf p) (shiftOf q) 1) (momentS M (shiftOf p) (shiftOf q) 2)) =
          mscal ⟨0, -1⟩ (mpow (moment0 M) 3)) := by
  obtain ⟨e, rfl⟩ := a_coin_whose_entries_are_of_the_least_weight_is_a_coin_of_quarter_turns M hq
  obtain ⟨hF, hl, hc, hw, hk⟩ := the_relay_from_the_continuum_at_rest e hr
  rcases hF with ⟨u, v, n, h⟩ | ⟨u, v, n, h⟩
  · obtain ⟨hT, hX, hY, hZ, hne⟩ :=
      every_frame_of_the_relay_has_a_cube_of_trace_not_nought_and_moments_of_trace_nought_not_nought u v n
    rw [← h] at hT hX hY hZ hne
    have hpq := (no_drift_and_something_moving_leave_the_trees_shifts_and_their_reverse _ hT hX hY hZ hne p q).1
      ⟨hd, hm⟩
    refine ⟨Or.inl ⟨u, v, n, h⟩, hpq, hl, hc, hw, hk, ?_⟩
    have hh := the_hand_for_the_relays_frames_with_the_trees_shifts_and_their_reverse u v n
    rw [← h] at hh
    rcases hpq with hpq | hpq <;> simp only [Prod.mk.injEq] at hpq <;> obtain ⟨rfl, rfl⟩ := hpq
    · exact Or.inl hh.1
    · exact Or.inr hh.2
  · obtain ⟨hT, hX, hY, hZ, hne⟩ :=
      every_frame_of_the_mirror_has_a_cube_of_trace_not_nought_and_moments_of_trace_nought_not_nought u v n
    rw [← h] at hT hX hY hZ hne
    have hpq := (no_drift_and_something_moving_leave_the_trees_shifts_and_their_reverse _ hT hX hY hZ hne p q).1
      ⟨hd, hm⟩
    refine ⟨Or.inr ⟨u, v, n, h⟩, hpq, hl, hc, hw, hk, ?_⟩
    have hh := the_hand_for_the_mirrors_frames_with_the_trees_shifts_and_their_reverse u v n
    rw [← h] at hh
    rcases hpq with hpq | hpq <;> simp only [Prod.mk.injEq] at hpq <;> obtain ⟨rfl, rfl⟩ := hpq
    · exact Or.inr hh.1
    · exact Or.inl hh.2

/-- 3. Conversely every frame of the relay or of its mirror, with the tree's shifts or their reverse, meets the four
premises. -/
theorem every_frame_with_the_trees_shifts_or_their_reverse_meets_the_four_premises (u v n : Fin 4) (p q : Fin 3)
    (hpq : (p, q) = (2, 0) ∨ (p, q) = (0, 2)) :
    (LeastEntries (frame u v n relayM) ∧ SettlesAtRest (frame u v n relayM) ∧
        NoDrift (frame u v n relayM) (shiftOf p) (shiftOf q) ∧ Moves (frame u v n relayM) (shiftOf p) (shiftOf q)) ∧
      (LeastEntries (frame u v n mirrorM) ∧ SettlesAtRest (frame u v n mirrorM) ∧
        NoDrift (frame u v n mirrorM) (shiftOf p) (shiftOf q) ∧
        Moves (frame u v n mirrorM) (shiftOf p) (shiftOf q)) := by
  obtain ⟨hT, hX, hY, hZ, hne⟩ :=
    every_frame_of_the_relay_has_a_cube_of_trace_not_nought_and_moments_of_trace_nought_not_nought u v n
  obtain ⟨hT', hX', hY', hZ', hne'⟩ :=
    every_frame_of_the_mirror_has_a_cube_of_trace_not_nought_and_moments_of_trace_nought_not_nought u v n
  obtain ⟨hS, hS'⟩ := every_frame_of_the_relay_or_of_its_mirror_settles_at_rest u v n
  obtain ⟨hL, hL'⟩ := every_frame_of_the_relay_or_its_mirror_has_entries_of_the_least_weight u v n
  exact ⟨⟨hL, hS, (no_drift_and_something_moving_leave_the_trees_shifts_and_their_reverse _ hT hX hY hZ hne p q).2 hpq⟩,
    ⟨hL', hS', (no_drift_and_something_moving_leave_the_trees_shifts_and_their_reverse _ hT' hX' hY' hZ' hne' p q).2
      hpq⟩⟩

theorem the_relay_is_its_own_frame : frame 0 0 0 relayM = relayM := by decide

/-- 4. The tree's walk, the relay with the tree's shifts, meets the four premises, and its hand is i. -/
theorem the_trees_walk_meets_the_four_premises_and_its_hand_is_i :
    (LeastEntries relayM ∧ SettlesAtRest relayM ∧ NoDrift relayM 1 (-1) ∧ Moves relayM 1 (-1)) ∧
      mmul (momentS relayM 1 (-1) 0) (mmul (momentS relayM 1 (-1) 1) (momentS relayM 1 (-1) 2)) =
        mscal ⟨0, 1⟩ (mpow (moment0 relayM) 3) := by
  have h := (every_frame_with_the_trees_shifts_or_their_reverse_meets_the_four_premises 0 0 0 2 0 (Or.inl rfl)).1
  have hh := (the_hand_for_the_relays_frames_with_the_trees_shifts_and_their_reverse 0 0 0).1
  rw [the_relay_is_its_own_frame] at h hh
  exact ⟨h, hh⟩

theorem the_two_hands_tell_apart_on_every_frame :
    ∀ u v n : Fin 4,
      mscal ⟨0, 1⟩ (mpow (moment0 (frame u v n relayM)) 3) ≠ mscal ⟨0, -1⟩ (mpow (moment0 (frame u v n relayM)) 3) ∧
      mscal ⟨0, 1⟩ (mpow (moment0 (frame u v n mirrorM)) 3) ≠ mscal ⟨0, -1⟩ (mpow (moment0 (frame u v n mirrorM)) 3) := by
  decide +kernel

/-- 5. With the occupant's knock, the hand is fixed: among the walks meeting the four premises, the three moments
multiply to i, the occupant's knock (record 200), times the cube's cube exactly for a frame of the relay with the
tree's shifts or a frame of its mirror with the reversed shifts. -/
theorem with_the_occupants_knock_the_hand_is_fixed (M : M2) (p q : Fin 3) (hq : LeastEntries M)
    (hr : SettlesAtRest M) (hd : NoDrift M (shiftOf p) (shiftOf q)) (hm : Moves M (shiftOf p) (shiftOf q)) :
    mmul (momentS M (shiftOf p) (shiftOf q) 0)
        (mmul (momentS M (shiftOf p) (shiftOf q) 1) (momentS M (shiftOf p) (shiftOf q) 2)) =
        mscal ⟨0, 1⟩ (mpow (moment0 M) 3) ↔
      (((∃ u v n : Fin 4, M = frame u v n relayM) ∧ (p, q) = (2, 0)) ∨
        ((∃ u v n : Fin 4, M = frame u v n mirrorM) ∧ (p, q) = (0, 2))) := by
  obtain ⟨hF, hpq, -⟩ := the_relay_walk_from_its_premises M p q hq hr hd hm
  constructor
  · intro hk
    rcases hF with ⟨u, v, n, h⟩ | ⟨u, v, n, h⟩
    · have hh := the_hand_for_the_relays_frames_with_the_trees_shifts_and_their_reverse u v n
      have hd2 := (the_two_hands_tell_apart_on_every_frame u v n).1
      rw [← h] at hh hd2
      rcases hpq with hpq | hpq
      · exact Or.inl ⟨⟨u, v, n, h⟩, hpq⟩
      · simp only [Prod.mk.injEq] at hpq; obtain ⟨rfl, rfl⟩ := hpq
        exact absurd (hk.symm.trans hh.2) hd2
    · have hh := the_hand_for_the_mirrors_frames_with_the_trees_shifts_and_their_reverse u v n
      have hd2 := (the_two_hands_tell_apart_on_every_frame u v n).2
      rw [← h] at hh hd2
      rcases hpq with hpq | hpq
      · simp only [Prod.mk.injEq] at hpq; obtain ⟨rfl, rfl⟩ := hpq
        exact absurd (hk.symm.trans hh.1) hd2
      · exact Or.inr ⟨⟨u, v, n, h⟩, hpq⟩
  · rintro (⟨⟨u, v, n, h⟩, hpq⟩ | ⟨⟨u, v, n, h⟩, hpq⟩) <;> simp only [Prod.mk.injEq] at hpq <;>
      obtain ⟨rfl, rfl⟩ := hpq <;> subst h
    · exact (the_hand_for_the_relays_frames_with_the_trees_shifts_and_their_reverse u v n).1
    · exact (the_hand_for_the_mirrors_frames_with_the_trees_shifts_and_their_reverse u v n).2

end APFSib.RelayClosed
