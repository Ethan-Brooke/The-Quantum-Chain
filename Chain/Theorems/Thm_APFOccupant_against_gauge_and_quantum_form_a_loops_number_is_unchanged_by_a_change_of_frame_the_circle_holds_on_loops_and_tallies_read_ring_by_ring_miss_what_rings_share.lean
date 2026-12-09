/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_against_gauge_and_quantum_form_a_loops_number_is_unchanged_by_a_change_of_frame_the_circle_holds_on_loops_and_tallies_read_ring_by_ring_miss_what_rings_share
title: Against gauge and quantum form: a loop's number is unchanged by a change of frame, the circle holds on loops, and
 tallies read ring by ring miss what rings share
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 13:54 Pacific: "let's check our evolving framework
 against gauge and quantum form to ensure we aren't missing anything"; to Sib's seat, 12:42: "how does this match with
 gauge and quantum form?". Sib, MSG 283 §5: "A gauge-invariant reading wants closed loops. Please check that the end
 holds for loops, not only runs." Imported: row 539 (the density step); row 536 (with rows 525 and 526: tallies,
 numbers, H2 and H3).
status: PROVED. Statements 1 to 3 are checks; statement 4 is a world (two families), not an end.
statement: in words. The quarter turns are 1, -1, i and -i: the units, and the numbers of the tube form's links.
 1. A change of frame at the places, by a quarter turn at each, leaves a loop's number as it is, and changes a run's
    number by a quarter turn (so its turn by a sign).
 2. A loop through the carrying link, closed by quarter turns, never comes back against its mirror if the link's
    number never does.
 3. The circle's end on loops: with closed loops at one place as the letters, so that every word's number is a
    holonomy, unchanged by any change of frame, the holonomies' turns come near every point of the circle once one
    loop's number is a quarter turn times a link's number that never comes back.
 4. Tallies read ring by ring miss what rings share. Two families of contexts of two rings, H3 with H3 and H2 with H2
    in one, H3 with H2 and H2 with H3 in the other, hold one tally, so one number on each ring. Yet the sum over
    their contexts of the product of the two rings' numbers is 0 for the first and 4 for the second.
note: What it finds. (Gauge) The circle's end of record (rows 531 and 539) speaks of the turns of runs, which a change
 of frame moves by a sign. Its gauge-invariant form, on loops, holds (statement 3), provided a loop through the
 carrying link is closed by quarter turns, as the tube form's links are. That the carrying link sits on such a
 loop is not shown here. (Quantum form) The ends
 read a context ring by ring: its number is one Gaussian number per ring, a sum, not a product. Statement 4 shows
 that two families the ends make one object differ in a product across rings, the kind of quantity a joint (tensor)
 reading keeps. Whether a context of rings is one occupant over several rings (the sum is then right) or several
 parts (a joint reading is then needed) is a reading for the author, not decided here. WHAT IT DOES NOT SHOW. That
 any record reads the product across rings. Born, or any probability: barred. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_a_link_whose_number_never_comes_back_against_its_mirror_gives_the_circle_so_every_raw_link_of_three_and_every_raw_link_of_unequal_counts_does
import Theorems.Thm_APFOccupant_every_tally_on_one_ring_has_one_reduced_tally_with_no_way_beside_its_reverse_and_the_same_number_and_a_held_family_that_holds_it

set_option autoImplicit false

namespace APFOccupant.GaugeCheck

open APFOccupant.AnyRings APFOccupant.LinkCircle APFOccupant.HeldRing APFPaper5.K1.SideAndRing

/-- The four quarter turns: the units of the whole Gaussian numbers, the numbers of the tube form's links. -/
theorem quarter_turn_facts (u : GaussianInt)
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) : u * star u = 1 ∧ u ^ 4 = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> constructor <;> decide

/-- **1. A change of frame at the places leaves a loop's number as it is, and changes a run's number by a quarter
turn.** Where each place's frame is turned by a quarter turn (the knock, applied place by place), a run from `a` to
`b` with number `z` reads `u_b * z * star u_a`. A loop (`a = b`) reads `z` again. -/
theorem a_change_of_frame_leaves_a_loops_number (u v z : GaussianInt)
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) (hv : v = 1 ∨ v = -1 ∨ v = ⟨0, 1⟩ ∨ v = ⟨0, -1⟩) :
    u * z * star u = z ∧ ∃ q : GaussianInt, (q = 1 ∨ q = -1 ∨ q = ⟨0, 1⟩ ∨ q = ⟨0, -1⟩) ∧ u * z * star v = q * z := by
  refine ⟨?_, u * star v, ?_, by ring⟩
  · rw [mul_comm u z, mul_assoc, (quarter_turn_facts u hu).1, mul_one]
  · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- **2. A loop through the carrying link, closed by quarter turns, never comes back either.** If `z` never comes back
against its mirror, neither does `u * z` for a quarter turn `u`. -/
theorem a_loop_through_the_link_never_comes_back (z u : GaussianInt)
    (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ star z ^ n) (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) :
    ∀ n : ℕ, 0 < n → (u * z) ^ n ≠ star (u * z) ^ n := by
  intro n hn e
  obtain ⟨h1, h4⟩ := quarter_turn_facts u hu
  have e2 : ((u * z) ^ n) ^ 2 * u ^ (2 * n) = (star (u * z) ^ n) ^ 2 * u ^ (2 * n) := by rw [e]
  apply hz (2 * n) (by omega)
  have lhs : ((u * z) ^ n) ^ 2 * u ^ (2 * n) = z ^ (2 * n) * (u ^ 4) ^ n := by ring
  have rhs : (star (u * z) ^ n) ^ 2 * u ^ (2 * n) = star z ^ (2 * n) * (u * star u) ^ (2 * n) := by
    rw [star_mul']; ring
  rw [lhs, rhs, h4, h1, one_pow, one_pow, mul_one, mul_one] at e2
  exact e2

/-- **3. The circle's end on loops.** Read the letters as closed loops at one place, so every word is a closed loop
and its number a holonomy, unchanged by any change of frame (statement 1). If some loop's number is a quarter turn
times the number of a link that never comes back, the holonomies' turns come near every point of the circle. -/
theorem the_circles_end_on_loops {Λ : Type*} (num : List (Λ × Bool) → GaussianInt) (turn : List (Λ × Bool) → Circle)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (c₀ : Λ) (z u : GaussianInt) (hloop : num [(c₀, true)] = u * z)
    (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ star z ^ n) (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn := by
  have key : ∀ n : ℕ, 0 < n → num [(c₀, true)] ^ n ≠ star (num [(c₀, true)]) ^ n := by
    rw [hloop]; exact a_loop_through_the_link_never_comes_back z u hz hu
  -- the density step of row 539, read with the loop as its letter
  let z₀ := num [(c₀, true)]
  let T := turn [(c₀, true)]
  have nz : z₀ ≠ 0 := by intro e; exact key 1 (by decide) (by simp [z₀, e])
  have u0 : ((z₀ : GaussianInt) : ℂ) ≠ 0 :=
    fun h => nz (GaussianInt.toComplex_injective (h.trans (map_zero _).symm))
  have v0 : ((star z₀ : GaussianInt) : ℂ) ≠ 0 := by
    rw [GaussianInt.toComplex_star]; exact (map_ne_zero _).mpr u0
  have ht : (T : ℂ) * ((star z₀ : GaussianInt) : ℂ) = ((z₀ : GaussianInt) : ℂ) := hturn _
  have eq (n : ℕ) : (T : ℂ) ^ n * ((star z₀ : GaussianInt) : ℂ) ^ n = ((z₀ : GaussianInt) : ℂ) ^ n := by
    rw [← mul_pow, ht]
  have infinite : ∀ n : ℕ, 0 < n → T ^ n ≠ 1 := by
    intro n p e
    have ee := eq n
    rw [← Circle.coe_pow, e, Circle.coe_one, one_mul] at ee
    apply key n p
    apply GaussianInt.toComplex_injective
    rw [map_pow, map_pow]
    exact ee.symm
  have rep : ∀ (c : Bool) (n : ℕ), num (List.replicate n (c₀, c)) = num [(c₀, c)] ^ n := by
    intro c n
    induction n with
    | zero => simpa using hnil
    | succ n ih => rw [List.replicate_succ, hcons, ih, pow_succ, mul_comm]
  apply (powers_of_a_turn_that_never_comes_back_are_dense T infinite).mono
  rintro _ ⟨m, rfl⟩
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · refine ⟨List.replicate n (c₀, true), ?_⟩
    apply Subtype.ext
    have a := hturn (List.replicate n (c₀, true))
    rw [rep, star_pow, map_pow, map_pow] at a
    simpa using mul_right_cancel₀ (pow_ne_zero n v0) (a.trans (eq n).symm)
  · refine ⟨List.replicate n (c₀, false), ?_⟩
    apply Subtype.ext
    have a := hturn (List.replicate n (c₀, false))
    rw [rep, hback, star_pow, star_star, map_pow, map_pow] at a
    have b : ((T : ℂ) ^ n)⁻¹ * ((z₀ : GaussianInt) : ℂ) ^ n = ((star z₀ : GaussianInt) : ℂ) ^ n := by
      rw [← eq n, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (Circle.coe_ne_zero T)), one_mul]
    simpa [zpow_neg] using mul_right_cancel₀ (pow_ne_zero n u0) (a.trans b.symm)

/-- **4. Tallies read ring by ring miss what the rings share.** Two families of contexts of two rings: in one, the
rings of each context agree (H3 with H3, H2 with H2); in the other they differ (H3 with H2, H2 with H3). They hold
one tally, so one number on each ring, and the ends at one tally and at a place make them one object. Yet the sum,
over each family's contexts, of the product of the two rings' numbers is 0 for the first and 4 for the second. -/
theorem tallies_read_ring_by_ring_miss_what_the_rings_share :
    tallyN ([![H3, H3], ![H2, H2]] : FamilyN 2) = tallyN ([![H3, H2], ![H2, H3]] : FamilyN 2) ∧
      (([![H3, H3], ![H2, H2]] : FamilyN 2).map fun c => numN (waysN c) 0 * numN (waysN c) 1).sum = 0 ∧
      (([![H3, H2], ![H2, H3]] : FamilyN 2).map fun c => numN (waysN c) 0 * numN (waysN c) 1).sum = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · funext v
    obtain ⟨k, x, y⟩ := v
    fin_cases k <;> cases x <;> cases y <;> decide
  · decide
  · decide

end APFOccupant.GaugeCheck
