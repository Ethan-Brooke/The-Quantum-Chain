/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPlace_the_circles_end_with_the_link_read_as_one_and_three_i_directly_row_436s_proof_so_that_no_four_part_number_is_reached_Sibs_statement_0_retyped_with_credit
title: The circle's end with the link read as one and three i directly: row 436's proof, so that no four-part number
 is reached. Sib's statement 0, retyped with credit
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 08:33 Pacific: "Let's get started while we wait for the
 sink" (read: the sync). RETYPED WITH CREDIT from Sib's side pass 3 (candidate tree, 2026-12-09):
 Candidates/Sib/Thm_APFOccupant_the_circles_end_on_the_occupants_calculus…, sha256 e7ef1f605fce310af5ca07dc6641a9980c715425545e4b97d52b9e9869319f09, statement 0, whose
 proof is row 436's with the link given as one and three i. Retyped because that file also holds definitions, which
 a theorem file of the master tree may not; the statement and proof are hers, unchanged but for the namespace. Rulings
 named: call 22 (record 118), call 29 (record 121). Imported: the gate of row 433.
status: PROVED, on the named hypotheses.
statement: Where a run's number composes along the run with one for the empty run (call 22), walking a link back
 carries the mirror of its number (call 29), one link reads one and three i, and each run's turn is its number
 against its mirror (call 29), the turns that runs carry come near every point of the circle.
note: The circle's end of row 436 with its link premise said of a Gaussian number, not of a four-part one. Row 522
 reads the link of three held ways as one and three i on the two-Gaussian number. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_the_circle_from_one_gate_a_tally_of_three_held_ways_against_its_mirror_turns_by_a_gate_of_infinite_order_whose_bounded_orbit_acts_effectively_and_comes_near_every_point

set_option autoImplicit false

namespace APFPlace.CircleCore

open Complex APFPaper5.TheCircle

/-- **Row 436's end, with the link given as one and three i directly** (Sib's statement 0). -/
theorem the_circles_end_where_a_link_reads_one_and_three_i
    {L : Type*} (num : List (L × Bool) → GaussianInt) (turn : List (L × Bool) → Circle)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (l₀ : L) (h13 : num [(l₀, true)] = ⟨1, 3⟩)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn := by
  have hst : star (⟨1, 3⟩ : GaussianInt) = ⟨1, -3⟩ := rfl
  have hrep : ∀ (b : Bool) (n : ℕ), num (List.replicate n (l₀, b)) = num [(l₀, b)] ^ n := by
    intro b n
    induction n with
    | zero => simpa using hnil
    | succ n ih => rw [List.replicate_succ, hcons, ih, pow_succ, mul_comm]
  obtain ⟨T, hT, -⟩ := the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths
  have c13 : ((⟨1, 3⟩ : GaussianInt) : ℂ) = 1 + 3 * I := by simp [GaussianInt.toComplex_def']
  have c13' : ((⟨1, -3⟩ : GaussianInt) : ℂ) = 1 - 3 * I := by
    simp [GaussianInt.toComplex_def']; ring
  have hz1 : (1 - 3 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hz2 : (1 + 3 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hin : ∀ m : ℤ, T ^ m ∈ Set.range turn := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · refine ⟨List.replicate n (l₀, true), ?_⟩
      apply Subtype.ext
      have h1 := hturn (List.replicate n (l₀, true))
      rw [hrep, h13, star_pow, hst, map_pow, map_pow, c13, c13'] at h1
      have h2 : (T : ℂ) ^ n * (1 - 3 * I) ^ n = (1 + 3 * I) ^ n := by rw [← mul_pow, hT]
      have := mul_right_cancel₀ (pow_ne_zero n hz1) (h1.trans h2.symm)
      simpa using this
    · refine ⟨List.replicate n (l₀, false), ?_⟩
      apply Subtype.ext
      have h1 := hturn (List.replicate n (l₀, false))
      rw [hrep, hback, h13, star_pow, star_star, hst, map_pow, map_pow, c13, c13'] at h1
      have h2 : (T : ℂ) ^ n * (1 - 3 * I) ^ n = (1 + 3 * I) ^ n := by rw [← mul_pow, hT]
      have hTn : (T : ℂ) ^ n ≠ 0 := pow_ne_zero n (Circle.coe_ne_zero T)
      have h3 : ((T : ℂ) ^ n)⁻¹ * (1 + 3 * I) ^ n = (1 - 3 * I) ^ n := by
        rw [← h2, ← mul_assoc, inv_mul_cancel₀ hTn, one_mul]
      have := mul_right_cancel₀ (pow_ne_zero n hz2) (h1.trans h3.symm)
      simpa [zpow_neg] using this
  exact (the_whole_powers_of_the_gates_turn_are_dense_in_the_circle T hT).mono
    (by rintro _ ⟨m, rfl⟩; exact hin m)


end APFPlace.CircleCore
