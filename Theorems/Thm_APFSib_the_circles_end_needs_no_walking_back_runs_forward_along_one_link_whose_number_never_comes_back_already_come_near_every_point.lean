/-
APF Foundation Ledger — theorem node (Sib, atom pass 8, 2026-12-11; not gated, not reviewed)
name: APFSib_the_circles_end_needs_no_walking_back_runs_forward_along_one_link_whose_number_never_comes_back_already_come_near_every_point
title: The circle's end needs no walking back: runs forward along one link whose number never comes back already come
 near every point
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 18:31: "ok lets work on this", on Sib's advice of 18:29 to try deriving counted
 items before adding any input. BASIS 51: hσ ("walking back is a map of the calculus that changes something") is
 reached at one site, the circle's end (APFOccupant.J3.the_circles_end_under_record_143), where it gives the mirror
 for backward hops. Row 531's lemma (APFOccupant.LinkCircle.the_circles_end_from_one_link_that_never_comes_back) uses
 the mirror only to reach the negative powers of the link's turn. In a compact group the positive powers of an
 element come as near every point as its integer powers do (Mathlib, denseRange_zpow_iff_pow), and the circle is
 compact. Imported: row 550's file (the circle's end and its lemmas), row 531's file (the integer powers of a turn
 that never comes back are dense), and one Mathlib module.
status: PROVED (standard axioms).
statement: in words.
 1. The positive powers of a turn that never comes back come near every point of the circle.
 2. (Row 531's lemma with no backward hop.) A run number that is one on the empty run and multiplies along a run,
    with some link's carried number never coming back against its mirror, and turns read off the numbers: the turns
    come near every point. Nothing is assumed of backward hops.
 3. (The circle's end with no walking back.) With hk, hread and hJ3, for every map σ of the Gaussian numbers taken for
    walking back, whatever it is, the turns runs carry come near every point of the circle.
 4. (Nothing is lost.) The circle's end as stated, with hσ, follows from 3.
 5. (Even when walking back changes nothing.) 3 holds with σ the identity: hσ is no premise of the circle's end.
note: What it does to the count. hσ is reached at the circle's end only; with 3 in that end's place, hσ is reached by
 no end. It says nothing against walking back being the mirror; it shows the circle's end does not need it. If a
 later end needs walking back to change something, hσ comes back as that end's premise. The premises the end keeps:
 hk (record 143's crossing), hread (call 8, with call 28 under it by R 171) and hJ3 (call 30). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_J3_as_ruled_in_record_143_some_link_carries_ways_both_sides_surviving_in_unequal_amounts_exactly_when_its_number_never_comes_back_and_the_circles_end_under_it
import Theorems.Thm_APFOccupant_a_link_whose_number_never_comes_back_against_its_mirror_gives_the_circle_so_every_raw_link_of_three_and_every_raw_link_of_unequal_counts_does
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

set_option autoImplicit false

namespace APFSib.CircleWithoutWalkingBack

open APFOccupant.AnyRings APFOccupant.Crossings APFOriented

/-- **1. The positive powers of a turn that never comes back come near every point of the circle.** -/
theorem the_positive_powers_of_a_turn_that_never_comes_back_are_dense (T : Circle)
    (inf : ∀ n : ℕ, 0 < n → T ^ n ≠ 1) : DenseRange (fun n : ℕ => T ^ n) :=
  denseRange_zpow_iff_pow.1 (APFOccupant.LinkCircle.powers_of_a_turn_that_never_comes_back_are_dense T inf)

/-- **2. Row 531's lemma with no backward hop.** -/
theorem the_circles_end_from_one_link_forward_only {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle) (carried : L → WayN 1 → ℤ)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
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
  have rep : ∀ n : ℕ, num (List.replicate n (l, true)) = num [(l, true)] ^ n := by
    intro n
    induction n with
    | zero => simpa using hnil
    | succ n ih => rw [List.replicate_succ, hcons, ih, pow_succ, mul_comm]
  apply (the_positive_powers_of_a_turn_that_never_comes_back_are_dense T infinite).mono
  rintro _ ⟨n, rfl⟩
  refine ⟨List.replicate n (l, true), ?_⟩
  apply Subtype.ext
  have a := hturn (List.replicate n (l, true))
  rw [rep, star_pow, map_pow, map_pow] at a
  simpa using mul_right_cancel₀ (pow_ne_zero n v) (a.trans (eq n).symm)

/-- **3. The circle's end with no walking back:** for every map taken for walking back, whatever it is. -/
theorem the_circles_end_with_no_walking_back {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hk : ∀ l z, cross l (iG * z) = iG * cross l z)
    (σ : GaussianInt →+* GaussianInt) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  the_circles_end_from_one_link_forward_only (runNum cross σ) _ carried
    (the_empty_runs_number_is_one cross σ) (a_runs_number_is_its_links_product cross hk σ)
    (fun l => by simp [runNum, runMap, hopMap, hread]) l₀
    ((APFOccupant.J3.J3_exactly_when_the_number_never_comes_back _).1 hJ3)
    (fun w => a_numbers_turn_times_its_mirror_is_the_number _)

/-- **4. Nothing is lost:** the circle's end as stated, with hσ, follows from 3; hσ is not used. -/
theorem the_circles_end_under_record_143_follows {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hk : ∀ l z, cross l (iG * z) = iG * cross l z)
    (σ : GaussianInt →+* GaussianInt) (_hσ : ∃ z, σ z ≠ z) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  the_circles_end_with_no_walking_back cross hk σ carried hread l₀ hJ3

/-- **5. Even when walking back changes nothing:** 3 with σ the identity. -/
theorem the_circles_end_with_walking_back_the_identity {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hk : ∀ l z, cross l (iG * z) = iG * cross l z)
    (carried : L → WayN 1 → ℤ) (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross (RingHom.id GaussianInt) w)) :=
  the_circles_end_with_no_walking_back cross hk (RingHom.id GaussianInt) carried hread l₀ hJ3

end APFSib.CircleWithoutWalkingBack
