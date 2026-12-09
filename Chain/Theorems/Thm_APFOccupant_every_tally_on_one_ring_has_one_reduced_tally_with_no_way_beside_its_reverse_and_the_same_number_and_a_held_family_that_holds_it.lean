/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_every_tally_on_one_ring_has_one_reduced_tally_with_no_way_beside_its_reverse_and_the_same_number_and_a_held_family_that_holds_it
title: Every tally on one ring has one reduced tally, with no way beside its reverse and the same number, and a held
 family that holds it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's packets 077 (Normal77: strip, stripFacts, unique) and 078 (Family78: rings,
 heldRings, ringsRead, oneList), retyped with credit on the master's own definitions (row 525, row 526, row 527's
 held_iff) and row 535. Second seat of the builder on both packets: MSG 215 and MSG 216. The author to this seat,
 2026-12-09 13:40 Pacific: "Yes, proceed. Let's get this on our tree."
status: PROVED.
statement: in words. On one ring, a tally has an integer count on each of the four ways.
 1. Reducing a tally keeps its number.
 2. A tally with counts not below zero reduces to one with counts not below zero and no way beside its reverse.
 3. One number, one reduced tally: a tally with counts not below zero and no way beside its reverse, with the
    number of a tally m (counts not below zero), is m reduced.
 4. The held family of a tally holds every ring held.
 5. For counts not below zero, the held family of a tally holds that tally.
 6. The family entry: every tally with counts not below zero has a held family whose tally is the reduced tally
    and whose number is the tally's; every tally with counts not below zero and the same number gives that same
    family.
note: What it is for. The first entry of the binding table for row 528's statement 13 (Auditor 021): a held family
 read off a number on one ring, the same family from every presentation of that number. In the Seeker's W-04
 instance (078, Family78.fieldAndBook) the number is the projected field of the original process; that instance is
 in the Seeker's tree, not the master. WHAT IT DOES NOT SHOW. That the original process's field is a tally of held
 rings: the family here represents a number; it makes no copies and charges nothing. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheReducedTallyOnOneRingEachWayLessWhatItsReverseCancelsAndTheHeldFamilyThatHoldsIt
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Theorems.Thm_APFOccupant_the_circles_link_which_three_held_ways_two_of_one_way_and_one_a_knock_from_it_read_norm_ten_and_for_every_other_mix_of_three_a_world_whose_turns_are_not_dense

set_option autoImplicit false

namespace APFOccupant.Reduced

open APFOccupant.AnyRings APFOccupant.TheMix APFPaper5.K1.SideAndRing APFOccupant.HeldRing

/-- The reduced tally, way by way. -/
theorem strip_at (m : WayN 1 → ℤ) :
    strip m (0, false, false) = m (0, false, false) - min (m (0, false, false)) (m (0, true, true)) ∧
    strip m (0, false, true) = m (0, false, true) - min (m (0, false, true)) (m (0, true, false)) ∧
    strip m (0, true, false) = m (0, true, false) - min (m (0, true, false)) (m (0, false, true)) ∧
    strip m (0, true, true) = m (0, true, true) - min (m (0, true, true)) (m (0, false, false)) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **1. Reducing keeps the number.** -/
theorem reducing_keeps_the_number (m : WayN 1 → ℤ) : numN (strip m) 0 = numN m 0 := by
  obtain ⟨s1, s2, s3, s4⟩ := strip_at m
  obtain ⟨p1, p2⟩ := numN_parts (strip m) 0
  obtain ⟨q1, q2⟩ := numN_parts m 0
  apply Zsqrtd.ext
  · rw [p1, q1, s1, s2, s3, s4]; omega
  · rw [p2, q2, s1, s2, s3, s4]; omega

/-- **2. The reduced tally of a tally with counts not below zero has counts not below zero, and no way beside its
reverse.** -/
theorem the_reduced_tally_has_no_way_beside_its_reverse (m : WayN 1 → ℤ) (hm : ∀ w, 0 ≤ m w) :
    (∀ w, 0 ≤ strip m w) ∧ ∀ w, strip m w = 0 ∨ strip m (oppN w) = 0 := by
  constructor
  · intro w
    simp only [strip]
    have := hm w
    omega
  · intro w
    obtain ⟨k, x, y⟩ := w
    simp only [strip, oppN, Bool.not_not]
    omega

/-- **3. One number, one reduced tally.** A tally with counts not below zero and no way beside its reverse, with the
number of `m`, is `m` reduced. -/
theorem one_number_one_reduced_tally (m l : WayN 1 → ℤ) (hm : ∀ w, 0 ≤ m w) (hl : ∀ w, 0 ≤ l w)
    (hR : ∀ w, l w = 0 ∨ l (oppN w) = 0) (e : numN l 0 = numN m 0) : strip m = l := by
  have r1 := hR (0, false, false)
  have r2 := hR (0, false, true)
  simp only [oppN, Bool.not_false, Bool.not_true] at r1 r2
  obtain ⟨p1, p2⟩ := numN_parts l 0
  obtain ⟨q1, q2⟩ := numN_parts m 0
  have e1 := congrArg Zsqrtd.re e
  have e2 := congrArg Zsqrtd.im e
  rw [p1, q1] at e1
  rw [p2, q2] at e2
  have a1 := hl (0, false, false); have a2 := hl (0, false, true)
  have a3 := hl (0, true, false); have a4 := hl (0, true, true)
  have b1 := hm (0, false, false); have b2 := hm (0, false, true)
  have b3 := hm (0, true, false); have b4 := hm (0, true, true)
  obtain ⟨s1, s2, s3, s4⟩ := strip_at m
  funext w
  obtain ⟨k, x, y⟩ := w
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases x <;> cases y
  · rw [s1]
    rcases le_total (m (0, false, false)) (m (0, true, true)) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · rw [s2]
    rcases le_total (m (0, false, true)) (m (0, true, false)) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · rw [s3]
    rcases le_total (m (0, true, false)) (m (0, false, true)) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · rw [s4]
    rcases le_total (m (0, true, true)) (m (0, false, false)) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

/-- **4. The held family holds every ring held.** -/
theorem the_held_family_is_held (t : WayN 1 → ℤ) : ∀ c ∈ rings t, ∀ i, held (c i) := by
  intro c hc i
  simp only [rings, List.mem_append, List.mem_replicate] at hc
  rcases hc with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
    simp only [ringOf, held_iff] <;> tauto

/-- **5. The held family holds its tally:** for counts not below zero, the tally `rings t` holds is `t`. -/
theorem the_held_family_holds_its_tally (t : WayN 1 → ℤ) (ht : ∀ w, 0 ≤ t w) : tallyN (rings t) = t := by
  have a1 := ht (0, false, false); have a2 := ht (0, false, true)
  have a3 := ht (0, true, false); have a4 := ht (0, true, true)
  funext v
  obtain ⟨k, x, y⟩ := v
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases x <;> cases y <;>
    simp [rings, tallyN, List.sum_replicate, waysN, ringOf, H1, H2, H3, H4] <;> omega

/-- **6. The family entry.** For every tally on one ring with counts not below zero there is a held family whose
tally is the reduced tally and whose number is the tally's; and every tally with counts not below zero and that
number gives that same family. -/
theorem the_family_entry (m : WayN 1 → ℤ) (hm : ∀ w, 0 ≤ m w) :
    ∃ fam : FamilyN 1, (∀ c ∈ fam, ∀ i, held (c i)) ∧ tallyN fam = strip m ∧
      numN (tallyN fam) 0 = numN m 0 ∧
      ∀ m' : WayN 1 → ℤ, (∀ w, 0 ≤ m' w) → numN m' 0 = numN m 0 → rings (strip m') = fam := by
  obtain ⟨hp, hr⟩ := the_reduced_tally_has_no_way_beside_its_reverse m hm
  refine ⟨rings (strip m), the_held_family_is_held _, the_held_family_holds_its_tally _ hp, ?_, ?_⟩
  · rw [the_held_family_holds_its_tally _ hp, reducing_keeps_the_number]
  · intro m' hm' e
    rw [one_number_one_reduced_tally m' (strip m) hm' hp hr ((reducing_keeps_the_number m).trans e.symm)]

end APFOccupant.Reduced
