/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_round_keeps_each_of_four_walks_apart_evenly_spaced_places_lie_on_one_oddly_spaced_reach_all_four_and_along_one_axis_each_part_moves_its_own_way
title: The round keeps each of four walks apart; evenly spaced places lie on one, oddly spaced reach all four; and
 along one axis each part moves its own way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 08:24 Pacific: "Yes", to "Shall I build the Dirac end's coupling from
 holds at a share of places and test it against the 20 November lead?". Used: the tree's round of ticks
 (APFOne.RoundWalk.roundTicks, row 1641) and pass 754's theorems that a round reads eight places only and that the
 relay three times turns a number by 2 + 2i.
status: RESEARCH, record 196. Not of record.
statement: in words. A place's walk is the pair (x - y, y - z), each read mod 2: four walks.
 1. A field nought off one walk is, after a round, still nought off that walk; and so after any number of rounds.
    The tree's walk on the whole grid is four walks that never meet.
 2. A place an even number of steps away along every axis lies on the same walk. So the places of a cubic pattern
    of even spacing all lie on one walk.
 3. With an odd spacing L, the places 0, (L,0,0), (0,L,0) and (0,0,L) lie on the four different walks.
 4. A field that varies only along the first axis: a round moves the part on the heading with the axis one place
    ahead and the other part one place behind, each turned by 2 + 2i (the eighth turn at the scale of the square
    root of eight), with no mixing of the parts.
note: What it means. By script (holds_at_a_share.py, in this packet), a hold coupling the two hands at one place in
 L cubed: with L even the pattern lies on one walk (2, 3) and the other three stay massless, so the rest turn read
 off the whole grid is nought; with L odd it reaches all four. This appears to be the cause of the misfit at shares
 1/8 and 1/64 found along the second axis on 20 November (pass 146); that reading is not typed. By 4, holds on
 planes across the first axis, every L places, meet each part of a field that is uniform across the planes once
 every L rounds: thinned along the travel is thinned in time, so the rest turn is the hold's angle over L exactly,
 as the 20 November tee-up found. Physics, by hand: the four walks are the four places where the walk's bands
 touch nought, at momenta (0,0,0), (pi,pi,0), (pi,0,pi) and (0,pi,pi): lattice doubling. WHAT IT DOES NOT SHOW.
 Anything about holds, hands or masses; the script's numbers. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_a_round_of_ticks_is_a_walk_on_the_eight_body_diagonals_the_relay_three_times_is_an_eighth_turn_two_rounds_are_the_knock_and_three_anticommuting_maps_multiply_to_the_knock

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid APFOne.RoundWalk

namespace APFSib.FourWalks

/-- 1. **The round keeps a field on its walk.** A field nought off the walk (a, b) is, after a round, nought off it. -/
theorem the_round_keeps_a_field_on_its_walk (ψ : V3 → Num4) (a b : ℤ)
    (hψ : ∀ Q : V3, ¬((Q.x - Q.y) % 2 = a ∧ (Q.y - Q.z) % 2 = b) → ψ Q = ⟨0, 0, 0, 0⟩)
    (P : V3) (hP : ¬((P.x - P.y) % 2 = a ∧ (P.y - P.z) % 2 = b)) :
    roundTicks ψ P = ⟨0, 0, 0, 0⟩ := by
  apply a_round_of_ticks_reads_eight_places <;> apply hψ <;> simp only [ahead, behind] <;> omega

/-- 1. **And after any number of rounds.** -/
theorem every_number_of_rounds_keeps_a_field_on_its_walk (n : ℕ) (ψ : V3 → Num4) (a b : ℤ)
    (hψ : ∀ Q : V3, ¬((Q.x - Q.y) % 2 = a ∧ (Q.y - Q.z) % 2 = b) → ψ Q = ⟨0, 0, 0, 0⟩)
    (P : V3) (hP : ¬((P.x - P.y) % 2 = a ∧ (P.y - P.z) % 2 = b)) :
    (roundTicks^[n] ψ) P = ⟨0, 0, 0, 0⟩ := by
  induction n generalizing P with
  | zero => exact hψ P hP
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact the_round_keeps_a_field_on_its_walk _ a b (fun Q hQ => ih Q hQ) P hP

/-- 2. A place an even number of steps away along every axis lies on the same walk. -/
theorem a_place_an_even_number_of_steps_away_on_each_axis_lies_on_the_same_walk (p : V3) (u v w : ℤ) :
    ((p.x + 2 * u) - (p.y + 2 * v)) % 2 = (p.x - p.y) % 2 ∧
      ((p.y + 2 * v) - (p.z + 2 * w)) % 2 = (p.y - p.z) % 2 := by
  omega

/-- 2. So the places of a cubic pattern of even spacing L all lie on the walk of its origin, (0, 0). -/
theorem the_places_of_an_evenly_spaced_pattern_all_lie_on_one_walk (L : ℤ) (hL : L % 2 = 0) (a b c : ℤ) :
    (L * a - L * b) % 2 = 0 ∧ (L * b - L * c) % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = 2 * m := ⟨L / 2, by omega⟩
  have e1 : 2 * m * a - 2 * m * b = 2 * (m * a - m * b) := by ring
  have e2 : 2 * m * b - 2 * m * c = 2 * (m * b - m * c) := by ring
  rw [e1, e2]
  exact ⟨Int.mul_emod_right _ _, Int.mul_emod_right _ _⟩

/-- 3. With an odd spacing L, the origin and the places L along each axis lie on the four different walks:
(0, 0), (1, 0), (1, 1) and (0, 1). -/
theorem the_places_of_an_oddly_spaced_pattern_reach_all_four_walks (L : ℤ) (hL : L % 2 = 1) :
    (((0 : ℤ) - 0) % 2 = 0 ∧ ((0 : ℤ) - 0) % 2 = 0) ∧
    ((L - 0) % 2 = 1 ∧ ((0 : ℤ) - 0) % 2 = 0) ∧
    ((0 - L) % 2 = 1 ∧ (L - 0) % 2 = 1) ∧
    (((0 : ℤ) - 0) % 2 = 0 ∧ (0 - L) % 2 = 1) := by
  omega

/-- 4. **Along one axis each part moves its own way.** For a field that varies only along the first axis, a round
moves the part on the heading with the axis one place ahead and the other part one place behind, each turned by
2 + 2i, with no mixing of the parts. -/
theorem a_field_varying_only_along_the_first_axis_has_each_part_moved_one_place_its_own_way_by_a_round
    (φ : ℤ → Num4) (P : V3) :
    roundTicks (fun Q => φ Q.x) P =
      ⟨2 * (φ (P.x - 1)).r - 2 * (φ (P.x - 1)).x, 2 * (φ (P.x - 1)).r + 2 * (φ (P.x - 1)).x,
        2 * (φ (P.x + 1)).y - 2 * (φ (P.x + 1)).z, 2 * (φ (P.x + 1)).y + 2 * (φ (P.x + 1)).z⟩ := by
  have h1 := the_relay_three_times_turns_by_two_plus_two_i (φ (P.x - 1))
  have h2 := the_relay_three_times_turns_by_two_plus_two_i (φ (P.x + 1))
  simp only [roundTicks, tickField, ahead, behind]
  rw [Num4.ext_iff] at h1 h2
  simp only [relay] at h1 h2 ⊢
  ext <;> simp only <;> omega

end APFSib.FourWalks
