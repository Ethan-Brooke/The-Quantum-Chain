/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_a_link_whose_number_never_comes_back_against_its_mirror_gives_the_circle_so_every_raw_link_of_three_and_every_raw_link_of_unequal_counts_does
title: A link whose number never comes back against its mirror gives the circle, so every raw link of three and every
 raw link of unequal counts does
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's packet 077 (Frontier77: densePowers, linkOfInfiniteOrder), retyped with credit
 on the master's own definitions; second seat of the builder, MSG 215 (rebuilt here; composed with row 534 there).
 The author to this seat, 2026-12-09 13:40 Pacific: "Yes, proceed. Let's get this on our tree." Rulings named: call
 22 (hnil, hcons), call 29 (hback, hturn), call 8's reading (record 141, hread), as in row 531. Imported: row 534.
status: PROVED, on the named hypotheses.
statement: in words.
 1. A turn of the circle that never comes back has powers that come near every point of the circle.
 2. Under row 531's hypotheses, with one link whose number never comes back against its mirror, the turns runs
    carry come near every point of the circle. Nothing is assumed of the other links or of the link's size.
 3. So every link carrying three held ways with no way beside its reverse and not all one way gives the circle:
    all eight working mixes (row 534, statement 5).
 4. And every such link with its two counts unequal, of any size (row 534, statement 3).
note: What it changes. Rows 533 and 534 left open that the seven other working mixes give the circle; statement 3
 closes it. With row 533, at three ways the circle holds exactly for the working mix. Statement 4 covers the
 Seeker's W-04 field (078), 32 FT and 64 TT, if a link of the original process carries it. WHAT IT DOES NOT SHOW.
 That any original link carries such a tally: for W-04 the reading of the edge's two rows is not fixed by the
 process (078 PhaseCheck; 079 paidModes). No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_a_raw_tally_on_one_ring_with_no_way_beside_its_reverse_and_not_all_one_way_turns_by_infinite_order_exactly_when_its_two_counts_differ_at_three_ways_the_eight_mixes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

set_option autoImplicit false

namespace APFOccupant.LinkCircle

open APFOccupant.AnyRings

/-- **1. A turn that never comes back has powers that come near every point of the circle.** (The Seeker's
`densePowers`, 077, retyped.) -/
theorem powers_of_a_turn_that_never_comes_back_are_dense (T : Circle) (inf : ∀ n : ℕ, 0 < n → T ^ n ≠ 1) :
    DenseRange (fun n : ℤ => T ^ n) := by
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hsurj : Function.Surjective (AddCircle.toCircle (T := 2 * Real.pi)) := by
    intro w
    obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle h2π).surjective w
    exact ⟨a, by rw [← AddCircle.homeomorphCircle_apply h2π]; exact ha⟩
  obtain ⟨a, ha⟩ := hsurj T
  have hord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro k hk hka
    apply inf k hk
    rw [← ha, ← AddCircle.toCircle_nsmul, hka, AddCircle.toCircle_zero]
  have hd : DenseRange (fun n : ℤ => n • a) := AddCircle.denseRange_zsmul_iff.mpr hord
  have hfun : (fun n : ℤ => T ^ n) = AddCircle.toCircle ∘ (fun n : ℤ => n • a) := by
    funext n
    simp only [Function.comp_apply, AddCircle.toCircle_zsmul, ha]
  rw [hfun]
  exact hsurj.denseRange.comp hd AddCircle.continuous_toCircle

/-- **2. The circle's end from one link whose number never comes back against its mirror.** Row 531's hypotheses,
with the link's carried tally any tally whose number never comes back; nothing is assumed of the other links.
(The Seeker's `linkOfInfiniteOrder`, 077, retyped.) -/
theorem the_circles_end_from_one_link_that_never_comes_back {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle) (carried : L → WayN 1 → ℤ)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (hread : ∀ l, num [(l, true)] = numN (carried l) 0)
    (l : L) (inf : ∀ n : ℕ, 0 < n → numN (carried l) 0 ^ n ≠ star (numN (carried l) 0) ^ n)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn := by
  let z := num [(l, true)]
  let T := turn [(l, true)]
  have hn : ∀ n : ℕ, 0 < n → z ^ n ≠ star z ^ n := by unfold z; rw [hread]; exact inf
  have nz : z ≠ 0 := by intro e; exact hn 1 (by decide) (by simp [e])
  have u : ((z : GaussianInt) : ℂ) ≠ 0 :=
    fun h => nz (GaussianInt.toComplex_injective (h.trans (map_zero _).symm))
  have v : ((star z : GaussianInt) : ℂ) ≠ 0 := by
    rw [GaussianInt.toComplex_star]
    exact (map_ne_zero _).mpr u
  have ht : (T : ℂ) * ((star z : GaussianInt) : ℂ) = ((z : GaussianInt) : ℂ) := hturn _
  have eq (n : ℕ) : (T : ℂ) ^ n * ((star z : GaussianInt) : ℂ) ^ n = ((z : GaussianInt) : ℂ) ^ n := by
    rw [← mul_pow, ht]
  have infinite : ∀ n : ℕ, 0 < n → T ^ n ≠ 1 := by
    intro n p e
    have ee := eq n
    rw [← Circle.coe_pow, e, Circle.coe_one, one_mul] at ee
    apply hn n p
    apply GaussianInt.toComplex_injective
    rw [map_pow, map_pow]
    exact ee.symm
  have rep : ∀ (c : Bool) (n : ℕ), num (List.replicate n (l, c)) = num [(l, c)] ^ n := by
    intro c n
    induction n with
    | zero => simpa using hnil
    | succ n ih => rw [List.replicate_succ, hcons, ih, pow_succ, mul_comm]
  apply (powers_of_a_turn_that_never_comes_back_are_dense T infinite).mono
  rintro _ ⟨m, rfl⟩
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · refine ⟨List.replicate n (l, true), ?_⟩
    apply Subtype.ext
    have a := hturn (List.replicate n (l, true))
    rw [rep, star_pow, map_pow, map_pow] at a
    simpa using mul_right_cancel₀ (pow_ne_zero n v) (a.trans (eq n).symm)
  · refine ⟨List.replicate n (l, false), ?_⟩
    apply Subtype.ext
    have a := hturn (List.replicate n (l, false))
    rw [rep, hback, star_pow, star_star, map_pow, map_pow] at a
    have b : ((T : ℂ) ^ n)⁻¹ * ((z : GaussianInt) : ℂ) ^ n = ((star z : GaussianInt) : ℂ) ^ n := by
      rw [← eq n, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (Circle.coe_ne_zero T)), one_mul]
    simpa [zpow_neg] using mul_right_cancel₀ (pow_ne_zero n u) (a.trans b.symm)

/-- **3. Every raw link of three gives the circle:** a link carrying three held ways, with no way beside its
reverse and not all one way (row 534, statement 5). All eight working mixes, not only row 525's. -/
theorem every_raw_link_of_three_gives_the_circle {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle) (carried : L → WayN 1 → ℤ)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (hread : ∀ l, num [(l, true)] = numN (carried l) 0) (l₀ : L)
    (h0 : ∀ v, 0 ≤ carried l₀ v) (h3 : ∑ v, carried l₀ v = 3)
    (hR1 : ∀ v, carried l₀ v = 0 ∨ carried l₀ (oppN v) = 0)
    (hR2 : ∃ v v', v ≠ v' ∧ 0 < carried l₀ v ∧ 0 < carried l₀ v')
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn :=
  the_circles_end_from_one_link_that_never_comes_back num turn carried hnil hcons hback hread l₀
    (APFOccupant.RawTally.at_three_ways_a_raw_tally_turns_by_infinite_order _ h0 h3 hR1 hR2) hturn

/-- **4. Every raw link of unequal counts gives the circle,** of any size (row 534, statement 3). -/
theorem every_raw_link_of_unequal_counts_gives_the_circle {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle) (carried : L → WayN 1 → ℤ)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (hread : ∀ l, num [(l, true)] = numN (carried l) 0) (l₀ : L)
    (h0 : ∀ v, 0 ≤ carried l₀ v)
    (hR1 : ∀ v, carried l₀ v = 0 ∨ carried l₀ (oppN v) = 0)
    (hR2 : ∃ v v', v ≠ v' ∧ 0 < carried l₀ v ∧ 0 < carried l₀ v')
    (hdiff : ∀ v v', v ≠ v' → 0 < carried l₀ v → 0 < carried l₀ v' → carried l₀ v ≠ carried l₀ v')
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn :=
  the_circles_end_from_one_link_that_never_comes_back num turn carried hnil hcons hback hread l₀
    ((APFOccupant.RawTally.a_raw_tally_turns_by_infinite_order_exactly_when_its_two_counts_differ
      _ h0 hR1 hR2).2 hdiff) hturn

end APFOccupant.LinkCircle
