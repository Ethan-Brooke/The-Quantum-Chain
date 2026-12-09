/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_J3_as_ruled_in_record_143_some_link_carries_ways_both_sides_surviving_in_unequal_amounts_exactly_when_its_number_never_comes_back_and_the_circles_end_under_it
title: J3 as ruled in record 143: some link carries ways both sides of which survive in unequal amounts, exactly when
 its number never comes back; and the circle's end under it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 143: the author to this seat, 2026-12-09 14:30 Pacific, "Confirmed proceed",
 confirming the rulings Sib relays (MSG 282, 12:37; MSG 284, 14:24): J3 restated, "Some link carries ways two sides
 of which survive in their oriented multiplicity, in unequal amounts"; and a crossing keeps side-by-side drawing and
 the knock (hk), the basement's side-by-side sentence and ruling A said of links. Imported: Sib's side pass 8 (row
 547, crossings as maps of the calculus); row 539 (the circle from one link that never comes back); row 534 (a
 number comes back exactly on the axes and diagonals).
status: PROVED, on the named hypotheses.
statement: in words. On one ring, a tally's true side is way (false, false) against its reverse, and its false side
 is way (false, true) against its reverse; what survives of each is its oriented multiplicity there.
 1. The tally's number is (u + v) + (u - v) i, with u and v what survives of the true and false sides.
 2. J3 as ruled holds of a tally (both sides survive, in amounts of unequal size) exactly when its number never
    comes back against its mirror.
 3. Row 525's three held ways meet J3, and so does the Seeker's W-04 field on one edge (32 of way (false, true), 64
    of way (true, true)).
 4. The circle's end under record 143: a crossing keeps side-by-side drawing and the knock (hk); walking back is a
    map of the calculus that changes something (hσ); a link is read as the number of the ways it carries (hread,
    call 8, record 141); some link meets J3 (hJ3). Then the turns runs carry come near every point of the circle.
 5. A world meets every premise of 4 together.
note: What it changes. J3 no longer names three, or a mix: what the circle needs of a link is exactly that both
 sides survive in unequal amounts (2). Calls 22 and 29's mirror are theorems from hk and hσ (side pass 8). Under
 record 125 the turn's meaning, the number against its mirror, is call 29's and is still counted. WHAT IT DOES NOT
 SHOW. That an original link carries such ways (for W-04, the reading of the edge's two rows is the open item). The
 gauge-invariant form on loops (row 541) for this end. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_crossings_as_maps_of_the_calculus
import Theorems.Thm_APFOccupant_a_link_whose_number_never_comes_back_against_its_mirror_gives_the_circle_so_every_raw_link_of_three_and_every_raw_link_of_unequal_counts_does

set_option autoImplicit false

namespace APFOccupant.J3

open APFOccupant.AnyRings APFOccupant.Crossings APFOriented

/-- **1. A tally's number on one ring, by the two sides' oriented multiplicities.** With `u` what survives of the
true side (way (false, false) against its reverse) and `v` what survives of the false side (way (false, true) against
its reverse), the number is `(u + v) + (u - v) i`. -/
theorem the_number_by_the_two_sides (t : WayN 1 → ℤ) :
    (numN t 0).re = omult oppN t (0, false, false) + omult oppN t (0, false, true) ∧
      (numN t 0).im = omult oppN t (0, false, false) - omult oppN t (0, false, true) := by
  obtain ⟨p1, p2⟩ := numN_parts t 0
  simp only [omult, oppN, Bool.not_false, Bool.not_true]
  constructor <;> [rw [p1]; rw [p2]] <;> ring

/-- **2. J3 as ruled exactly when the number never comes back.** "Some link carries ways two sides of which survive in
their oriented multiplicity, in unequal amounts": both sides' oriented multiplicities are not nought and differ in
size, exactly when the tally's number never comes back against its mirror. -/
theorem J3_exactly_when_the_number_never_comes_back (t : WayN 1 → ℤ) :
    (omult oppN t (0, false, false) ≠ 0 ∧ omult oppN t (0, false, true) ≠ 0 ∧
        omult oppN t (0, false, false) ≠ omult oppN t (0, false, true) ∧
        omult oppN t (0, false, false) ≠ -omult oppN t (0, false, true)) ↔
      ∀ n : ℕ, 0 < n → numN t 0 ^ n ≠ star (numN t 0) ^ n := by
  have key : (∀ n : ℕ, 0 < n → numN t 0 ^ n ≠ star (numN t 0) ^ n) ↔
      ¬ ((numN t 0).re = 0 ∨ (numN t 0).im = 0 ∨ (numN t 0).re = (numN t 0).im ∨
        (numN t 0).re = -(numN t 0).im) := by
    rw [← APFOccupant.RawTally.comes_back_exactly_on_the_axes_and_diagonals]
    constructor
    · rintro h ⟨n, hn, e⟩; exact h n hn e
    · intro h n hn e; exact h ⟨n, hn, e⟩
  rw [key]
  obtain ⟨hre, him⟩ := the_number_by_the_two_sides t
  rw [hre, him]
  generalize omult oppN t (0, false, false) = u
  generalize omult oppN t (0, false, true) = v
  omega

/-- **3. Row 525's three held ways meet J3,** and so does the Seeker's W-04 field on one edge (078: 32 of way
(false, true) and 64 of way (true, true)). -/
theorem three_ways_and_the_W04_field_meet_J3 :
    (omult oppN threeWays (0, false, false) ≠ 0 ∧ omult oppN threeWays (0, false, true) ≠ 0 ∧
        omult oppN threeWays (0, false, false) ≠ omult oppN threeWays (0, false, true) ∧
        omult oppN threeWays (0, false, false) ≠ -omult oppN threeWays (0, false, true)) ∧
      (let w : WayN 1 → ℤ := fun v => if v = (0, false, true) then 32 else if v = (0, true, true) then 64 else 0
       omult oppN w (0, false, false) ≠ 0 ∧ omult oppN w (0, false, true) ≠ 0 ∧
        omult oppN w (0, false, false) ≠ omult oppN w (0, false, true) ∧
        omult oppN w (0, false, false) ≠ -omult oppN w (0, false, true)) := by
  decide

/-- **4. The circle's end under record 143.** A crossing keeps side-by-side drawing and the knock (`hk`, ruling A
said of links); walking back is a map of the calculus that changes something (`hσ`); a link is read as the number of
the ways it carries (`hread`, call 8, record 141); and some link carries ways both sides of which survive in their
oriented multiplicity, in unequal amounts (`hJ3`, J3 as ruled in record 143). Then the turns runs carry come near
every point of the circle. No premise of call 22 or call 29: the product and the mirror are theorems (side pass 8),
the turn a name. -/
theorem the_circles_end_under_record_143 {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hk : ∀ l z, cross l (iG * z) = iG * cross l z)
    (σ : GaussianInt →+* GaussianInt) (hσ : ∃ z, σ z ≠ z) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  APFOccupant.LinkCircle.the_circles_end_from_one_link_that_never_comes_back (runNum cross σ) _ carried
    (the_empty_runs_number_is_one cross σ) (a_runs_number_is_its_links_product cross hk σ)
    (walking_back_carries_the_mirror cross σ hσ) (fun l => by simp [runNum, runMap, hopMap, hread])
    l₀ ((J3_exactly_when_the_number_never_comes_back _).1 hJ3)
    (fun w => a_numbers_turn_times_its_mirror_is_the_number _)

/-- **5. A world meets every premise of 4 together:** one link, crossing by multiplication by 1 + 3i, walking back by
the mirror, carrying row 525's three held ways. -/
theorem a_world_meets_the_end_under_record_143 :
    ∃ (cross : Unit → GaussianInt →+ GaussianInt) (σ : GaussianInt →+* GaussianInt) (carried : Unit → WayN 1 → ℤ),
      (∀ l z, cross l (iG * z) = iG * cross l z) ∧ (∃ z, σ z ≠ z) ∧
      (∀ l, cross l 1 = numN (carried l) 0) ∧
      (omult oppN (carried ()) (0, false, false) ≠ 0 ∧ omult oppN (carried ()) (0, false, true) ≠ 0 ∧
        omult oppN (carried ()) (0, false, false) ≠ omult oppN (carried ()) (0, false, true) ∧
        omult oppN (carried ()) (0, false, false) ≠ -omult oppN (carried ()) (0, false, true)) := by
  obtain ⟨cross, σ, carried, h1, h2, h3, h4⟩ := a_world_meets_the_crossings_end
  exact ⟨cross, σ, carried, h1, h2, h3, by rw [h4]; exact three_ways_and_the_W04_field_meet_J3.1⟩

end APFOccupant.J3
