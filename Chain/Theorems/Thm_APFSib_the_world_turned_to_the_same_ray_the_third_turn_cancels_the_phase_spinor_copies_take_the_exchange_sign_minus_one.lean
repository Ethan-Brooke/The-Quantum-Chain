/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_the_world_turned_to_the_same_ray_the_third_turn_cancels_the_phase_spinor_copies_take_the_exchange_sign_minus_one
title: The world turned to the same ray. The third turn cancels the phase; spinor copies take the exchange sign
 minus one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 04:56: "Your one sentence sure sounds like Möbius"; 04:59: "Yes the spend the
 packet" (Sib 593).
status: theorems on supplied definitions: Num4 (APFPaper6), six definition files of Sib's (f8b239d, f365280,
 b45caa3, a9b1cf7, bc59a30, f224856) copied byte for byte, and this packet's turns of the whole world. Research
 under record 196; no count change.
statement: in words.
 1. The turns compose as the turns of space do: the first half turn after the second is the third; the third turn
    carries the first half turn to the second and the second to the third; the first half turn twice turns both
    frames once round and keeps the places. The third turn doubles a frame's weight four times over, so it is
    twice a turn.
 2. Where the place p lies square to the second axis, the second half turn of the whole world is bc59a30's band
    rotated onto itself: it ends with the copies' places exchanged and the first frame turned once round.
 3. Suppose a full turn of the whole world keeps the amplitude, and each of the four turns of the whole world
    carries it to a multiple of itself, the third turn's multiple not nought: the moved world is the same ray.
    Then, where the amplitude is not nought somewhere, each half turn's multiple is one. The third turn cancels
    the phase.
 4. Add the exchange sign s and frames that a full turn negates. If the amplitude is not nought on one band about
    the second axis, s = -1. Condition (c) of bc59a30 is here a theorem of statement 3, not a premise.
 5. The control: frames that a full turn keeps give s = +1 under the same premises.
 6. The same with the band about the third axis, the shape of Seeker 267's raw input, f with K f.
 7. The premises of 4 and 6 can all hold: singletAmp, with multiples one, one, one and four, nought nowhere on
    either band tested.
 8. The three half turns alone, as rays, leave the sign open: tripletAmp is odd in each frame, kept by the
    exchange, carried by the three half turns to minus itself, minus itself and itself, and not nought on a band
    about the second axis. The third turn carries it to no multiple of itself.
 9. With the quarter turn about the third axis in place of the third turn: the quarter turn carries the first half
    turn to the second, so the third half turn's multiple is one, and on a band about the third axis spinor copies
    take the sign minus one.
 10. But the quarter turn does not settle the band about the second axis: tripletAmp is carried by the quarter turn
    to twice itself, so it meets every premise of 9 but the band, with sign +1 and amplitude on a band about the
    second axis.
 11. The premise is not the sign restated: an amplitude odd in each frame, negated by the exchange and not nought on
    a band about the second axis, singletAmp times the sum of the squares of the copies' first coordinates, is
    carried by the third turn to no multiple of itself. The sign holds there and the moved world is not the same ray.
note: What it shows. The Möbius premise can be put as a sentence about moving the whole world, not about one state:
 each turn of the whole world gives the same ray. With a turn that mixes the axes, the phase cancels and the band's
 condition follows; the sign of spinor copies is then minus one, given amplitude on one half-twisted band. The
 half turns alone do not do it (8). What it rests on: that the two copies are the whole world; that moving the
 whole world gives the same ray (record 213 and the record-null common phase are readings toward it, neither
 ruled); for the band about the second axis, a turn that mixes the axes, the third turn, which is not found on file
 (9, 10: the quarter turn about the third axis, on file for places, settles only the band about its own axis); that the frame turns are turns of space (P8, by hand); and amplitude on one band.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWholeWorldTurnedThreeHalfTurnsAndAThirdTurnOfTwoCopiesInSpace
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.WorldTurned

open APFPaper6.TurnRule3 APFSib.Exclusion APFSib.TheBand APFSib.BreakingTheBand

/-- 1. The turns compose as the turns of space do. -/
theorem the_turns_of_the_world_compose_as_the_turns_of_space_do :
    (∀ c : Pos3 × Num4, turnX (turnY c) = turnZ c) ∧
      (∀ c : Pos3 × Num4, turnThird (turnX c) = turnY (turnThird c)) ∧
      (∀ c : Pos3 × Num4, turnThird (turnY c) = turnZ (turnThird c)) ∧
      (∀ c : Pos3 × Num4, turnX (turnX c) = (c.1, neg4 c.2)) ∧
      (∀ q : Num4, (thirdTurn q).r ^ 2 + (thirdTurn q).x ^ 2 + (thirdTurn q).y ^ 2 + (thirdTurn q).z ^ 2 =
        4 * (q.r ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2)) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun q => ?_⟩
  · obtain ⟨⟨p1, p2, p3⟩, ⟨r, x, y, z⟩⟩ := c
    ext <;> simp only [turnX, turnY, turnZ, copyTurn, rotX, rotY, rotZ, halfTurnX, headTurn, otherHalfTurn] <;>
      ring
  · obtain ⟨⟨p1, p2, p3⟩, ⟨r, x, y, z⟩⟩ := c
    ext <;> simp only [turnX, turnY, turnThird, copyTurn, rotX, rotY, rotThird, halfTurnX, headTurn,
      thirdTurn] <;> ring
  · obtain ⟨⟨p1, p2, p3⟩, ⟨r, x, y, z⟩⟩ := c
    ext <;> simp only [turnY, turnZ, turnThird, copyTurn, rotY, rotZ, rotThird, headTurn, otherHalfTurn,
      thirdTurn] <;> ring
  · obtain ⟨⟨p1, p2, p3⟩, ⟨r, x, y, z⟩⟩ := c
    ext <;> simp only [turnX, copyTurn, rotX, halfTurnX, neg4] <;> ring
  · simp only [thirdTurn]; ring

/-- The second half turn takes a copy at p, square to the second axis, to the opposite place. -/
theorem the_second_half_turn_on_the_band_about_the_second_axis (p : Pos3) (hp : p.2.1 = 0) (f : Num4) :
    turnY (p, f) = (negP p, headTurn f) ∧ turnY (negP p, headTurn f) = (p, neg4 f) := by
  obtain ⟨p1, p2, p3⟩ := p
  simp only at hp
  subst hp
  obtain ⟨r, x, y, z⟩ := f
  simp [turnY, copyTurn, rotY, negP, headTurn, neg4]

/-- 2. The second half turn of the whole world is the band rotated onto itself. -/
theorem the_second_half_turn_of_the_world_is_the_band_rotated_onto_itself (p : Pos3) (hp : p.2.1 = 0)
    (f : Num4) :
    (turnY (band p (negP p) f).1, turnY (band p (negP p) f).2) = rigidHalfTurn (band p (negP p) f) ∧
      rigidHalfTurn (band p (negP p) f) = ((negP p, headTurn f), (p, neg4 f)) := by
  obtain ⟨h1, h2⟩ := the_second_half_turn_on_the_band_about_the_second_axis p hp f
  refine ⟨?_, ?_⟩
  · simp only [band, rigidHalfTurn, h1, h2]
    simp [headTurn, neg4]
  · simp [band, rigidHalfTurn, headTurn, neg4]

/-- 3. A world turned to the same ray is unchanged by each half turn: the third turn cancels the phase. -/
theorem a_world_turned_to_the_same_ray_is_unchanged_by_each_half_turn {R : Type} [CommRing R] [IsDomain R]
    (ψ : Pos3 × Num4 → Pos3 × Num4 → R)
    (hfull : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) (d.1, neg4 d.2) = ψ c d)
    (a b e w : R)
    (hX : ∀ c d, ψ (turnX c) (turnX d) = a * ψ c d)
    (hY : ∀ c d, ψ (turnY c) (turnY d) = b * ψ c d)
    (hZ : ∀ c d, ψ (turnZ c) (turnZ d) = e * ψ c d)
    (hT : ∀ c d, ψ (turnThird c) (turnThird d) = w * ψ c d) (hw : w ≠ 0)
    (c0 d0 : Pos3 × Num4) (hne : ψ c0 d0 ≠ 0) : a = 1 ∧ b = 1 ∧ e = 1 := by
  obtain ⟨hXY, hTX, hTY, hXX, -⟩ := the_turns_of_the_world_compose_as_the_turns_of_space_do
  -- a * a = 1
  have haa : (a * a - 1) * ψ c0 d0 = 0 := by
    have h1 := hX (turnX c0) (turnX d0)
    rw [hXX, hXX, hfull, hX] at h1
    linear_combination -h1
  have haa' : a * a = 1 := by
    have := (mul_eq_zero.mp haa).resolve_right hne
    linear_combination this
  -- a * b = e
  have hab : (a * b - e) * ψ c0 d0 = 0 := by
    have h1 := hX (turnY c0) (turnY d0)
    rw [hXY, hXY, hY, hZ] at h1
    linear_combination -h1
  have hab' : a * b = e := by
    have := (mul_eq_zero.mp hab).resolve_right hne
    linear_combination this
  -- a = b
  have hwab : (w * (a - b)) * ψ c0 d0 = 0 := by
    have h1 := hT (turnX c0) (turnX d0)
    rw [hTX, hTX, hY, hX, hT] at h1
    linear_combination -h1
  have hab2 : a = b := by
    have h2 := (mul_eq_zero.mp hwab).resolve_right hne
    have h3 := (mul_eq_zero.mp h2).resolve_left hw
    linear_combination h3
  -- b = e
  have hwbe : (w * (b - e)) * ψ c0 d0 = 0 := by
    have h1 := hT (turnY c0) (turnY d0)
    rw [hTY, hTY, hZ, hY, hT] at h1
    linear_combination -h1
  have hbe : b = e := by
    have h2 := (mul_eq_zero.mp hwbe).resolve_right hne
    have h3 := (mul_eq_zero.mp h2).resolve_left hw
    linear_combination h3
  -- a = 1
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at haa'
    simp at haa'
  have ha1 : a = 1 := by
    have h4 : a * (a - 1) = 0 := by
      rw [← hab2] at hab'
      rw [← hbe, ← hab2] at hab'
      linear_combination hab'
    have h5 := (mul_eq_zero.mp h4).resolve_left ha0
    linear_combination h5
  refine ⟨ha1, ?_, ?_⟩
  · rw [← hab2, ha1]
  · rw [← hbe, ← hab2, ha1]

/-- 4. Spin and statistics from the world turned to the same ray, on a band about the second axis. -/
theorem spin_and_statistics_from_the_world_turned {R : Type} [CommRing R] [IsDomain R]
    (ψ : Pos3 × Num4 → Pos3 × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (hodd1 : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) d = -ψ c d)
    (hodd2 : ∀ c d : Pos3 × Num4, ψ c (d.1, neg4 d.2) = -ψ c d)
    (a b e w : R)
    (hX : ∀ c d, ψ (turnX c) (turnX d) = a * ψ c d)
    (hY : ∀ c d, ψ (turnY c) (turnY d) = b * ψ c d)
    (hZ : ∀ c d, ψ (turnZ c) (turnZ d) = e * ψ c d)
    (hT : ∀ c d, ψ (turnThird c) (turnThird d) = w * ψ c d) (hw : w ≠ 0)
    (p : Pos3) (hp : p.2.1 = 0) (f : Num4) (hne : ψ (p, f) (negP p, headTurn f) ≠ 0) : s = -1 := by
  have hfull : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) (d.1, neg4 d.2) = ψ c d := by
    intro c d
    rw [hodd1, hodd2 c d]
    ring
  obtain ⟨-, hb, -⟩ :=
    a_world_turned_to_the_same_ray_is_unchanged_by_each_half_turn ψ hfull a b e w hX hY hZ hT hw _ _ hne
  obtain ⟨h1, h2⟩ := the_second_half_turn_on_the_band_about_the_second_axis p hp f
  have hc := hY (p, f) (negP p, headTurn f)
  rw [h1, h2, hb, hexch (p, neg4 f) (negP p, headTurn f)] at hc
  have hodd := hodd1 (p, f) (negP p, headTurn f)
  simp only at hodd
  rw [hodd] at hc
  have h : (1 + s) * ψ (p, f) (negP p, headTurn f) = 0 := by linear_combination -hc
  have h1' : 1 + s = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1'

/-- 5. The control: frames kept by a full turn give the exchange sign +1. -/
theorem where_a_full_turn_keeps_the_frames_the_world_turned_gives_plus_one {R : Type} [CommRing R] [IsDomain R]
    (ψ : Pos3 × Num4 → Pos3 × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (heven1 : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) d = ψ c d)
    (heven2 : ∀ c d : Pos3 × Num4, ψ c (d.1, neg4 d.2) = ψ c d)
    (a b e w : R)
    (hX : ∀ c d, ψ (turnX c) (turnX d) = a * ψ c d)
    (hY : ∀ c d, ψ (turnY c) (turnY d) = b * ψ c d)
    (hZ : ∀ c d, ψ (turnZ c) (turnZ d) = e * ψ c d)
    (hT : ∀ c d, ψ (turnThird c) (turnThird d) = w * ψ c d) (hw : w ≠ 0)
    (p : Pos3) (hp : p.2.1 = 0) (f : Num4) (hne : ψ (p, f) (negP p, headTurn f) ≠ 0) : s = 1 := by
  have hfull : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) (d.1, neg4 d.2) = ψ c d := by
    intro c d
    rw [heven1, heven2 c d]
  obtain ⟨-, hb, -⟩ :=
    a_world_turned_to_the_same_ray_is_unchanged_by_each_half_turn ψ hfull a b e w hX hY hZ hT hw _ _ hne
  obtain ⟨h1, h2⟩ := the_second_half_turn_on_the_band_about_the_second_axis p hp f
  have hc := hY (p, f) (negP p, headTurn f)
  rw [h1, h2, hb, hexch (p, neg4 f) (negP p, headTurn f)] at hc
  have hev := heven1 (p, f) (negP p, headTurn f)
  simp only at hev
  rw [hev] at hc
  have h : (s - 1) * ψ (p, f) (negP p, headTurn f) = 0 := by linear_combination hc
  have h1' : s - 1 = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1'

/-- The third half turn takes a copy at p, square to the third axis, to the opposite place. -/
theorem the_third_half_turn_on_the_band_about_the_third_axis (p : Pos3) (hp : p.2.2 = 0) (f : Num4) :
    turnZ (p, f) = (negP p, otherHalfTurn f) ∧ turnZ (negP p, otherHalfTurn f) = (p, neg4 f) := by
  obtain ⟨p1, p2, p3⟩ := p
  simp only at hp
  subst hp
  obtain ⟨r, x, y, z⟩ := f
  simp [turnZ, copyTurn, rotZ, negP, otherHalfTurn, neg4]

/-- 6. The same on a band about the third axis: f with K f, the shape of Seeker 267's raw input. -/
theorem spin_and_statistics_from_the_world_turned_on_the_band_about_the_third_axis {R : Type} [CommRing R]
    [IsDomain R] (ψ : Pos3 × Num4 → Pos3 × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (hodd1 : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) d = -ψ c d)
    (hodd2 : ∀ c d : Pos3 × Num4, ψ c (d.1, neg4 d.2) = -ψ c d)
    (a b e w : R)
    (hX : ∀ c d, ψ (turnX c) (turnX d) = a * ψ c d)
    (hY : ∀ c d, ψ (turnY c) (turnY d) = b * ψ c d)
    (hZ : ∀ c d, ψ (turnZ c) (turnZ d) = e * ψ c d)
    (hT : ∀ c d, ψ (turnThird c) (turnThird d) = w * ψ c d) (hw : w ≠ 0)
    (p : Pos3) (hp : p.2.2 = 0) (f : Num4) (hne : ψ (bandAboutZ p f).1 (bandAboutZ p f).2 ≠ 0) :
    s = -1 := by
  simp only [bandAboutZ] at hne
  have hfull : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) (d.1, neg4 d.2) = ψ c d := by
    intro c d
    rw [hodd1, hodd2 c d]
    ring
  obtain ⟨-, -, he⟩ :=
    a_world_turned_to_the_same_ray_is_unchanged_by_each_half_turn ψ hfull a b e w hX hY hZ hT hw _ _ hne
  obtain ⟨h1, h2⟩ := the_third_half_turn_on_the_band_about_the_third_axis p hp f
  have hc := hZ (p, f) (negP p, otherHalfTurn f)
  rw [h1, h2, he, hexch (p, neg4 f) (negP p, otherHalfTurn f)] at hc
  have hodd := hodd1 (p, f) (negP p, otherHalfTurn f)
  simp only at hodd
  rw [hodd] at hc
  have h : (1 + s) * ψ (p, f) (negP p, otherHalfTurn f) = 0 := by linear_combination -hc
  have h1' : 1 + s = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1'

/-- 7. The premises of 4 and 6 can all hold. -/
theorem the_premises_of_spin_and_statistics_from_the_world_turned_can_all_hold :
    (∀ c d, singletAmp d c = -1 * singletAmp c d) ∧
      (∀ c d : Pos3 × Num4, singletAmp (c.1, neg4 c.2) d = -singletAmp c d) ∧
      (∀ c d : Pos3 × Num4, singletAmp c (d.1, neg4 d.2) = -singletAmp c d) ∧
      (∀ c d, singletAmp (turnX c) (turnX d) = 1 * singletAmp c d) ∧
      (∀ c d, singletAmp (turnY c) (turnY d) = 1 * singletAmp c d) ∧
      (∀ c d, singletAmp (turnZ c) (turnZ d) = 1 * singletAmp c d) ∧
      (∀ c d, singletAmp (turnThird c) (turnThird d) = 4 * singletAmp c d) ∧
      singletAmp ((1, 0, 0), ⟨1, 0, 0, 0⟩) (negP (1, 0, 0), headTurn ⟨1, 0, 0, 0⟩) ≠ 0 ∧
      singletAmp (bandAboutZ (1, 0, 0) ⟨1, 0, 0, 1⟩).1 (bandAboutZ (1, 0, 0) ⟨1, 0, 0, 1⟩).2 ≠ 0 := by
  refine ⟨fun c d => ?_, fun c d => ?_, fun c d => ?_, fun c d => ?_, fun c d => ?_, fun c d => ?_,
    fun c d => ?_, ?_, ?_⟩
  · simp only [singletAmp]; ring
  · simp only [singletAmp, neg4]; ring
  · simp only [singletAmp, neg4]; ring
  · simp only [singletAmp, turnX, copyTurn, halfTurnX]; ring
  · simp only [singletAmp, turnY, copyTurn, headTurn]; ring
  · simp only [singletAmp, turnZ, copyTurn, otherHalfTurn]; ring
  · simp only [singletAmp, turnThird, copyTurn, thirdTurn]; ring
  · simp [singletAmp, headTurn]
  · simp [singletAmp, bandAboutZ, otherHalfTurn]

/-- 8. The three half turns alone, as rays, leave the sign open. -/
theorem the_three_half_turns_alone_as_rays_leave_the_sign_open :
    (∀ c d, tripletAmp d c = 1 * tripletAmp c d) ∧
      (∀ c d : Pos3 × Num4, tripletAmp (c.1, neg4 c.2) d = -tripletAmp c d) ∧
      (∀ c d : Pos3 × Num4, tripletAmp c (d.1, neg4 d.2) = -tripletAmp c d) ∧
      (∀ c d, tripletAmp (turnX c) (turnX d) = -1 * tripletAmp c d) ∧
      (∀ c d, tripletAmp (turnY c) (turnY d) = -1 * tripletAmp c d) ∧
      (∀ c d, tripletAmp (turnZ c) (turnZ d) = 1 * tripletAmp c d) ∧
      tripletAmp ((1, 0, 0), ⟨1, 0, 0, 0⟩) (negP (1, 0, 0), headTurn ⟨1, 0, 0, 0⟩) ≠ 0 ∧
      ¬ ∃ w : ℤ, ∀ c d, tripletAmp (turnThird c) (turnThird d) = w * tripletAmp c d := by
  refine ⟨fun c d => ?_, fun c d => ?_, fun c d => ?_, fun c d => ?_, fun c d => ?_, fun c d => ?_, ?_, ?_⟩
  · simp only [tripletAmp]; ring
  · simp only [tripletAmp, neg4]; ring
  · simp only [tripletAmp, neg4]; ring
  · simp only [tripletAmp, turnX, copyTurn, halfTurnX]; ring
  · simp only [tripletAmp, turnY, copyTurn, headTurn]; ring
  · simp only [tripletAmp, turnZ, copyTurn, otherHalfTurn]; ring
  · simp [tripletAmp, headTurn]
  · rintro ⟨w, hw⟩
    have h := hw ((0, 0, 0), ⟨1, 0, 0, 0⟩) ((0, 0, 0), ⟨0, 1, 0, 0⟩)
    simp [tripletAmp, turnThird, copyTurn, thirdTurn] at h

/-- The quarter turn carries the first half turn to the second, and it doubles a frame's weight. -/
theorem the_quarter_turn_carries_the_first_half_turn_to_the_second :
    (∀ c : Pos3 × Num4, turnQuarter (turnX c) = turnY (turnQuarter c)) ∧
      (∀ q : Num4, (quarterTurn q).r ^ 2 + (quarterTurn q).x ^ 2 + (quarterTurn q).y ^ 2 + (quarterTurn q).z ^ 2 =
        2 * (q.r ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2)) := by
  refine ⟨fun c => ?_, fun q => ?_⟩
  · obtain ⟨⟨p1, p2, p3⟩, ⟨r, x, y, z⟩⟩ := c
    ext <;> simp only [turnX, turnY, turnQuarter, copyTurn, rotX, rotY, rotQuarter, halfTurnX, headTurn,
      quarterTurn] <;> ring
  · simp only [quarterTurn]; ring

/-- 9. With the quarter turn about the third axis: on a band about that axis, spinor copies take minus one. -/
theorem with_the_quarter_turn_spinor_copies_take_minus_one_on_a_band_about_its_axis {R : Type} [CommRing R]
    [IsDomain R] (ψ : Pos3 × Num4 → Pos3 × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (hodd1 : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) d = -ψ c d)
    (hodd2 : ∀ c d : Pos3 × Num4, ψ c (d.1, neg4 d.2) = -ψ c d)
    (a b e v : R)
    (hX : ∀ c d, ψ (turnX c) (turnX d) = a * ψ c d)
    (hY : ∀ c d, ψ (turnY c) (turnY d) = b * ψ c d)
    (hZ : ∀ c d, ψ (turnZ c) (turnZ d) = e * ψ c d)
    (hQ : ∀ c d, ψ (turnQuarter c) (turnQuarter d) = v * ψ c d) (hv : v ≠ 0)
    (p : Pos3) (hp : p.2.2 = 0) (f : Num4) (hne : ψ (bandAboutZ p f).1 (bandAboutZ p f).2 ≠ 0) :
    e = 1 ∧ s = -1 := by
  simp only [bandAboutZ] at hne
  obtain ⟨hXY, -, -, hXX, -⟩ := the_turns_of_the_world_compose_as_the_turns_of_space_do
  obtain ⟨hQX, -⟩ := the_quarter_turn_carries_the_first_half_turn_to_the_second
  set c0 : Pos3 × Num4 := (p, f)
  set d0 : Pos3 × Num4 := (negP p, otherHalfTurn f)
  have hfull : ∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) (d.1, neg4 d.2) = ψ c d := by
    intro c d
    rw [hodd1, hodd2 c d]
    ring
  have haa : (a * a - 1) * ψ c0 d0 = 0 := by
    have h1 := hX (turnX c0) (turnX d0)
    rw [hXX, hXX, hfull, hX] at h1
    linear_combination -h1
  have haa' : a * a = 1 := by
    have := (mul_eq_zero.mp haa).resolve_right hne
    linear_combination this
  have hab : (a * b - e) * ψ c0 d0 = 0 := by
    have h1 := hX (turnY c0) (turnY d0)
    rw [hXY, hXY, hY, hZ] at h1
    linear_combination -h1
  have hab' : a * b = e := by
    have := (mul_eq_zero.mp hab).resolve_right hne
    linear_combination this
  have hvab : (v * (a - b)) * ψ c0 d0 = 0 := by
    have h1 := hQ (turnX c0) (turnX d0)
    rw [hQX, hQX, hY, hX, hQ] at h1
    linear_combination -h1
  have hab2 : a = b := by
    have h2 := (mul_eq_zero.mp hvab).resolve_right hne
    have h3 := (mul_eq_zero.mp h2).resolve_left hv
    linear_combination h3
  have he : e = 1 := by
    rw [← hab', ← hab2, haa']
  refine ⟨he, ?_⟩
  obtain ⟨h1, h2⟩ := the_third_half_turn_on_the_band_about_the_third_axis p hp f
  have hc := hZ (p, f) (negP p, otherHalfTurn f)
  rw [h1, h2, he, hexch (p, neg4 f) (negP p, otherHalfTurn f)] at hc
  have hodd := hodd1 (p, f) (negP p, otherHalfTurn f)
  simp only at hodd
  rw [hodd] at hc
  have h : (1 + s) * ψ (p, f) (negP p, otherHalfTurn f) = 0 := by linear_combination -hc
  have h1' : 1 + s = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1'

/-- 10. The quarter turn does not settle the band about the second axis. -/
theorem the_quarter_turn_leaves_the_band_about_the_second_axis_open :
    (∀ c d, tripletAmp (turnQuarter c) (turnQuarter d) = 2 * tripletAmp c d) ∧
      (∀ c d, singletAmp (turnQuarter c) (turnQuarter d) = 2 * singletAmp c d) ∧
      (∀ c d, tripletAmp d c = 1 * tripletAmp c d) ∧
      tripletAmp ((1, 0, 0), ⟨1, 0, 0, 0⟩) (negP (1, 0, 0), headTurn ⟨1, 0, 0, 0⟩) ≠ 0 ∧
      (∀ (p : Pos3) (f : Num4), tripletAmp (bandAboutZ p f).1 (bandAboutZ p f).2 = 0) := by
  refine ⟨fun c d => ?_, fun c d => ?_, fun c d => ?_, ?_, fun p f => ?_⟩
  · simp only [tripletAmp, turnQuarter, copyTurn, quarterTurn]; ring
  · simp only [singletAmp, turnQuarter, copyTurn, quarterTurn]; ring
  · simp only [tripletAmp]; ring
  · simp [tripletAmp, headTurn]
  · simp only [tripletAmp, bandAboutZ, otherHalfTurn]; ring

/-- 11. The premise is not the sign restated: the sign can hold where the moved world is not the same ray. -/
theorem the_sign_can_hold_where_the_moved_world_is_not_the_same_ray :
    let ψ : Pos3 × Num4 → Pos3 × Num4 → ℤ := fun c d => singletAmp c d * (c.1.1 ^ 2 + d.1.1 ^ 2)
    (∀ c d, ψ d c = -1 * ψ c d) ∧
      (∀ c d : Pos3 × Num4, ψ (c.1, neg4 c.2) d = -ψ c d) ∧
      (∀ c d : Pos3 × Num4, ψ c (d.1, neg4 d.2) = -ψ c d) ∧
      ψ ((1, 0, 0), ⟨1, 0, 0, 0⟩) (negP (1, 0, 0), headTurn ⟨1, 0, 0, 0⟩) ≠ 0 ∧
      ¬ ∃ w : ℤ, ∀ c d, ψ (turnThird c) (turnThird d) = w * ψ c d := by
  intro ψ
  refine ⟨fun c d => ?_, fun c d => ?_, fun c d => ?_, ?_, ?_⟩
  · simp only [ψ, singletAmp]; ring
  · simp only [ψ, singletAmp, neg4]; ring
  · simp only [ψ, singletAmp, neg4]; ring
  · simp [ψ, singletAmp, headTurn, negP]
  · rintro ⟨w, hw⟩
    have h := hw ((0, 0, 1), ⟨1, 0, 0, 0⟩) ((0, 0, 0), ⟨0, 0, 1, 0⟩)
    simp [ψ, singletAmp, turnThird, copyTurn, thirdTurn, rotThird] at h

end APFSib.WorldTurned
