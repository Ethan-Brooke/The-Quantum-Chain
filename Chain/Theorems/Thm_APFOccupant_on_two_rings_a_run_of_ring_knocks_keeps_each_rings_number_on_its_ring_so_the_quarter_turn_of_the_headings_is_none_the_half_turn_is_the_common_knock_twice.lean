/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_on_two_rings_a_run_of_ring_knocks_keeps_each_rings_number_on_its_ring_so_the_quarter_turn_of_the_headings_is_none_the_half_turn_is_the_common_knock_twice
title: On one occupant of two rings: a run of ring knocks keeps each ring's number on its own ring, so the quarter turn
 of the headings is no run of knocks; the half turn is the common knock twice; the quarter turn is the exchange of the
 rings followed by ring 0 knocked twice
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's MSG 286 section 2 (2) and MSG 287 section 3 (1): "is the quarter turn of two headings,
 taken as (u, v) to (-v, u) here, a run of knocks under record 122?" Record 144 (the author to this seat, 2026-12-09
 15:55 Pacific: "yes and yes"). Seeker 082: oriented82 (the exchange wire, then ring 0 knocked twice) and noLocalWord82,
 rebuilt at this seat. Auditor 022 ("this particular turn is not a run of those two displayed operators alone").
 Imported: Sib's side pass 12, as carried in this pass.
status: PROVED.
statement: in words. Of one occupant of two rings, with Sib's knocks (ring 0 alone, ring 1 alone, every ring).
 1. Every run of those knocks keeps a number on ring 0 on ring 0: ring 1 stays empty.
 2. So the quarter turn of the two headings, (u, v) to (-v, u), is no run of those knocks.
 3. The half turn of the headings, the quarter turn twice, is the common knock twice.
 4. The quarter turn is the two rings' numbers exchanged, then ring 0 knocked twice.
note: Record 122 asks that a turn of headings be shown a run of knocks. It is met by proof for the half turn (3), not
 for the quarter turn (2); the quarter turn stands on record 144. In the original W-04, the exchange of 4 is an allowed
 wire between the rings that the bare trial does not use (Seeker 082). Nothing here says which steps are primitive. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings

set_option autoImplicit false

namespace APFOccupant.TwoRings

/-- **1. A run of ring knocks keeps a number on ring 0 on ring 0.** -/
theorem a_run_of_ring_knocks_keeps_ring_1_empty (w : List (Two → Two))
    (hw : ∀ f ∈ w, f = knock0 ∨ f = knock1 ∨ f = knockAll) (u : GaussianInt) :
    (w.foldr (· ∘ ·) id ⟨u, 0⟩).v = 0 := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    have hf := hw f List.mem_cons_self
    have ih' := ih (fun g hg => hw g (List.mem_cons_of_mem f hg))
    simp only [List.foldr_cons, Function.comp_apply]
    rcases hf with rfl | rfl | rfl <;> simp [knock0, knock1, knockAll, ih']

/-- **2. The quarter turn of the headings is no run of ring knocks.** -/
theorem the_quarter_turn_of_the_headings_is_no_run_of_ring_knocks (w : List (Two → Two))
    (hw : ∀ f ∈ w, f = knock0 ∨ f = knock1 ∨ f = knockAll) :
    w.foldr (· ∘ ·) id ≠ turnHeadings := by
  intro h
  have := a_run_of_ring_knocks_keeps_ring_1_empty w hw 1
  rw [h] at this
  simp [turnHeadings] at this

/-- **3. The half turn of the headings is the common knock twice.** -/
theorem the_half_turn_of_the_headings_is_the_common_knock_twice (x : Two) :
    turnHeadings (turnHeadings x) = knockAll (knockAll x) := by
  ext <;> simp [turnHeadings, knockAll, iG]

/-- **4. The quarter turn is the rings' numbers exchanged, then ring 0 knocked twice.** -/
theorem the_quarter_turn_is_the_exchange_then_ring_0_knocked_twice (x : Two) :
    turnHeadings x = knock0 (knock0 ⟨x.v, x.u⟩) := by
  ext <;> simp [turnHeadings, knock0, iG]

end APFOccupant.TwoRings
