/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_the_circles_end_with_a_link_read_as_the_number_of_the_ways_it_carries_call_8s_reading_said_of_links_as_ruled_in_record_141
title: The circle's end with a link read as the number of the ways it carries: call 8's reading said of links, as ruled
 in record 141
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 10:54 Pacific: "i like it as worded here" (record 141),
 of call 8 restated: "A context is held rings. Whatever holds or carries held ways, a context or a link, is read as
 the number of those ways, a ring's ways being what tells its held states apart." From the candidate tree's file of
 the same content (the builder's own, side pass 486). Rulings named: call 22 (a run's number is its links' product);
 call 29 (walking back carries the mirror; a run's turn is its number against its mirror); call 30 as read by record
 140 (some link carries three held ways). Imported: row 528 (the circle's end on one ring; three held ways read
 1 + 3i); row 530 (the circle's world).
status: PROVED, on the named hypotheses.
statement: in words.
 1. Where a run's number is its links' product, walking back carries the mirror, a run's turn is its number against
    its mirror, every link is read as the number of the ways it carries (call 8's reading), and some link carries
    three held ways, two of one way and one of another (call 30): the turns runs carry come near every point of the
    circle.
 2. A world meets every hypothesis of statement 1 together.
note: What it changes. Call 28 (record 121: a link's number is the number of the ways it carries) is no premise: its
 reading is call 8's, said of links, and what the link carries is call 30's. With hread and hcarry together, this is
 row 528's circle end. WHAT IT DOES NOT SHOW. The need of hread in this form, which row 436's companion shows for
 call 28 in its earlier form. That a link carries ways the way a context holds them: that is what call 8, as ruled in
 record 141, says. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Theorems.Thm_APFOccupant_worlds_for_the_ends_of_basis_35_and_the_need_of_B01_and_the_sentence_at_the_ends_at_one_tally_and_at_a_place_and_of_the_sentence_at_runs_at_the_grid

set_option autoImplicit false

namespace APFOccupant.LinkRead

open APFOccupant.AnyRings

/-- **1. The circle's end, with the link read by the reading.** Where a run's number is its links' product (call 22),
walking back carries the mirror and a run's turn is its number against its mirror (call 29), a link is read as the
number of the ways it carries (`hread`: call 8's reading, record 141), and some link carries three held ways (call 30, `hcarry`): the turns runs
carry come near every point of the circle. -/
theorem the_circles_end_with_the_link_read_by_the_reading {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle) (carried : L → WayN 1 → ℤ)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (hread : ∀ l, num [(l, true)] = numN (carried l) 0)
    (l₀ : L) (hcarry : carried l₀ = threeWays)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn :=
  the_circles_end_on_one_ring num turn hnil hcons hback l₀ (by rw [hread, hcarry]) hturn

/-- **2. A world meets every hypothesis of the circle's end with the link read so.** -/
theorem a_world_meets_the_circles_end_with_the_link_read_so :
    ∃ (num : List (Unit × Bool) → GaussianInt) (turn : List (Unit × Bool) → Circle) (carried : Unit → WayN 1 → ℤ),
      num [] = 1 ∧ (∀ h w, num (h :: w) = num [h] * num w) ∧
      (∀ l, num [(l, false)] = star (num [(l, true)])) ∧
      (∀ l, num [(l, true)] = numN (carried l) 0) ∧ carried () = threeWays ∧
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) := by
  obtain ⟨num, turn, h1, h2, h3, h4, h5⟩ := APFOccupant.WorldsAtBasis35.a_world_meets_the_circles_end_on_one_ring
  exact ⟨num, turn, fun _ => threeWays, h1, h2, h3, fun l => by cases l; exact h4, rfl, h5⟩

end APFOccupant.LinkRead
