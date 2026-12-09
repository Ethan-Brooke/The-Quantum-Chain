/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_worlds_for_the_ends_of_basis_35_and_the_need_of_B01_and_the_sentence_at_the_ends_at_one_tally_and_at_a_place_and_of_the_sentence_at_runs_at_the_grid
title: Worlds for the ends of BASIS 35, and the need of B01 and the sentence at the ends at one tally and at a place,
 and of the sentence at runs at the grid
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; the sentence, installed at FOUNDATION_INPUTS
 2026-12-09.1, is taken here only as a hypothesis)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 10:28 Pacific: "I rule yes on all three" (record 140).
 The ends of BASIS 35: row 528 (Sib's, carried: the end at one tally, the family's sum, the end at a place, the
 field's end and the circle's end, for contexts of any number of held rings); row 529 (the grid's end on the places
 the runs reach); the K2 end. Imported: rows 525 to 529; row 524 (the grid world under the sentence); row 523 (the
 circle's world); row 522 (three held ways read 1 + 3i).
status: PROVED. No definition is added. Every world is written out in its statement.
statement: in words.
 1. For any number of rings, one world meets both hypotheses of the end at one tally and of the end at a place (B01,
    and that every record reads a family only through its ways' oriented multiplicity), with the objects the numbers.
 2. The sentence is needed there: with at least one ring, a world meets B01 in which two families of one tally, and
    so of one number, are two objects.
 3. B01 is needed there: with at least one ring, a world meets the sentence in which two families of one tally, and
    so of one number, are two objects.
 4. The grid of any number of axes meets every hypothesis of the grid's end on the places the runs reach.
 5. The sentence at runs is needed there: on one axis, a world meets every other hypothesis of that end, and its
    places reached are not the grid. Its places carry the run's length counted in threes, which a reading of
    oriented multiplicity cannot see: a hop back then a hop forward comes back to the count nought and not to the
    start.
 6. For any number of rings, a world meets the field's end on the place's own number: every ring held, and every
    ring's number at the place not nought.
 7. A world meets every hypothesis of the circle's end on one ring.
note: So none of BASIS 35's ends with hypotheses is empty, and at the ends at one tally and at a place each premise is
 needed. WHAT IT DOES NOT SHOW. The need of ruling A and B01 at the grid's end on the places reached, of the held
 premise at the field's end, and of the circle's premises, in their any-rings forms: for the two-ring forms these
 are Sib's companions and row 436's; for these forms they are asked of Sib. That these are the worlds of record. That
 any hypothesis is true of the world. That record 108's open condition holds. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Theorems.Thm_APFOriented_the_grids_end_said_of_the_places_the_runs_reach_so_no_call_says_every_place_is_reached_route_7_as_ruled
import Theorems.Thm_APFOriented_worlds_for_the_ends_under_the_sentence_now_in_the_basement_one_world_for_the_ends_at_one_tally_and_at_a_place_the_grid_meets_its_end_and_without_the_sentence_those_ends_fail
import Theorems.Thm_APFPlace_worlds_for_the_ends_on_the_two_Gaussian_number_it_is_Sibs_four_part_number_part_for_part_and_each_end_restated_on_it_has_a_world_meeting_its_hypotheses
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace APFOccupant.WorldsAtBasis35

open APFOccupant.AnyRings APFOriented APFOriented.Test APFPaper5.K1.SideAndRing

/-- **1. One world for the ends at one tally and at a place, any number of rings, with the objects the numbers.** -/
theorem one_world_meets_the_ends_at_one_tally_and_at_a_place (n : ℕ) :
    ∃ (obj : FamilyN n → (Fin n → GaussianInt)) (ρ : (Fin n × Bool) × ℤ → (Fin n → GaussianInt) → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      (∀ k fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam')) ∧
      ∀ fam fam', obj fam = obj fam' ↔ numN (tallyN fam) = numN (tallyN fam') := by
  let part : Bool → GaussianInt → ℤ := fun b z => if b then z.im else z.re
  refine ⟨fun fam => numN (tallyN fam), fun k o => decide (part k.1.2 (o k.1.1) = k.2), ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro o o' h
    have e : ∀ (k : Fin n) (b : Bool), part b (o k) = part b (o' k) := fun k b => by
      have := h ((k, b), part b (o k))
      simp only [decide_true, eq_comm (a := true), decide_eq_true_eq] at this
      exact this.symm
    funext k
    exact Zsqrtd.ext (by simpa [part] using e k false) (by simpa [part] using e k true)
  · intro k fam fam' h
    have e : numN (tallyN fam) = numN (tallyN fam') := (one_number_exactly_when_one_oriented_multiplicity _ _).2 h
    show decide (part k.1.2 (numN (tallyN fam) k.1.1) = k.2) = decide (part k.1.2 (numN (tallyN fam') k.1.1) = k.2)
    rw [e]

/-- Two contexts that differ only in ring 0's side, taken in the two orders, hold one tally. -/
theorem two_orders_hold_one_tally {n : ℕ} (a b : CtxN n) : tallyN [a, b] = tallyN [b, a] := by
  simp only [tallyN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_comm _ _

/-- **2. The sentence is needed at the ends at one tally and at a place.** -/
theorem without_the_sentence_two_families_of_one_tally_can_be_two_objects (n : ℕ) (hn : 0 < n) :
    ∃ (obj : FamilyN n → FamilyN n) (ρ : FamilyN n → FamilyN n → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      ∃ fam fam' : FamilyN n, tallyN fam = tallyN fam' ∧ numN (tallyN fam) = numN (tallyN fam') ∧
        obj fam ≠ obj fam' := by
  classical
  let a : CtxN n := fun _ => (true, fun _ => false)
  let b : CtxN n := fun k => if k = ⟨0, hn⟩ then (false, fun _ => false) else (true, fun _ => false)
  have ht := two_orders_hold_one_tally a b
  refine ⟨id, fun k o => decide (o = k), fun o o' h => ?_, [a, b], [b, a], ht, by rw [ht], ?_⟩
  · simpa using h o'
  · intro e
    have h1 : a = b := (List.cons.inj e).1
    have h2 : (a ⟨0, hn⟩).1 = (b ⟨0, hn⟩).1 := by rw [h1]
    simp [a, b] at h2

/-- **3. B01 is needed at the ends at one tally and at a place.** With no record at all, the sentence holds, and two
families of one tally and one number are two objects. -/
theorem without_B01_two_families_of_one_tally_can_be_two_objects (n : ℕ) (hn : 0 < n) :
    ∃ (obj : FamilyN n → FamilyN n) (ρ : Empty → FamilyN n → Bool),
      (∀ k fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam')) ∧
      ∃ fam fam' : FamilyN n, tallyN fam = tallyN fam' ∧ numN (tallyN fam) = numN (tallyN fam') ∧
        obj fam ≠ obj fam' := by
  obtain ⟨obj, ρ, -, fam, fam', h1, h2, h3⟩ := without_the_sentence_two_families_of_one_tally_can_be_two_objects n hn
  exact ⟨id, fun k _ => k.elim, fun k => k.elim, fam, fam', h1, h2, fun e => h3 (by rw [show fam = fam' from e])⟩

/-- **4. The grid of `d` axes meets every hypothesis of the grid's end on the places the runs reach.** -/
theorem the_grid_meets_every_hypothesis_of_the_grids_end_on_the_places_reached (d : ℕ) :
    ∃ (hop : Fin d × Bool → (Fin d → ℤ) → (Fin d → ℤ)) (reach : List (Fin d × Bool) → (Fin d → ℤ))
      (cnt : List (Fin d × Bool) → Fin d → ℤ) (ρ : (Fin d → ℤ) → (Fin d → ℤ) → Bool) (ctx : (Fin d → ℤ) → Unit),
      reach [] = 0 ∧ (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧
      (∀ p q, ctx p = ctx q) ∧
      (∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → ρ k (reach w) = ρ k (reach w')) ∧
      (∀ w, reach w = 0 → cnt w = 0) := by
  obtain ⟨hop, reach, cnt, ρ, ctx, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ :=
    APFOriented.WorldsUnderTheSentence.the_grid_meets_every_hypothesis_of_the_grids_end_under_the_sentence d
  exact ⟨hop, reach, cnt, ρ, ctx, h1, h2, h3, h4, h6, h7, h8, h9⟩

/-- **5. The sentence at runs is needed at the grid's end on the places reached.** On one axis, let a place be a whole
point with the run's length counted in threes; a hop moves the point a unit and adds one to the length. Every other
hypothesis holds, and the places reached are not the grid: a hop back then a hop forward reaches a place other than
the start that every such map would have to send to nought. -/
theorem without_the_sentence_at_runs_the_places_reached_need_not_be_the_grid :
    ∃ (hop : Fin 1 × Bool → (Fin 1 → ℤ) × ZMod 3 → (Fin 1 → ℤ) × ZMod 3) (o : (Fin 1 → ℤ) × ZMod 3)
      (reach : List (Fin 1 × Bool) → (Fin 1 → ℤ) × ZMod 3) (cnt : List (Fin 1 × Bool) → Fin 1 → ℤ)
      (hr0 : reach [] = o) (ρ : (Fin 1 → ℤ) × ZMod 3 → (Fin 1 → ℤ) × ZMod 3 → Bool)
      (ctx : (Fin 1 → ℤ) × ZMod 3 → Unit),
      (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧ (∀ p q, ctx p = ctx q) ∧ (∀ w, reach w = o → cnt w = 0) ∧
      ¬ ∃ e : {p // ∃ w, reach w = p} ≃ (Fin 1 → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
        (∀ (i : Fin 1) (p q : {p // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
        ∀ (i : Fin 1) (p q : {p // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 := by
  let hop : Fin 1 × Bool → (Fin 1 → ℤ) × ZMod 3 → (Fin 1 → ℤ) × ZMod 3 :=
    fun h p => ((if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + p.1, p.2 + 1)
  let reach : List (Fin 1 × Bool) → (Fin 1 → ℤ) × ZMod 3 := fun w => w.foldr hop (0, 0)
  refine ⟨hop, (0, 0), reach, fun w => (reach w).1, rfl, fun k p => decide (p = k), fun _ => (),
    fun _ _ => rfl, rfl, fun _ _ => rfl, fun p q h => by simpa [eq_comm] using h q, fun _ _ => rfl,
    fun w hw => by show (reach w).1 = 0; rw [hw], ?_⟩
  rintro ⟨e, he0, he1, he2⟩
  let p0 : {p // ∃ w, reach w = p} := ⟨(0, 0), [], rfl⟩
  let p1 : {p // ∃ w, reach w = p} := ⟨reach [((0 : Fin 1), false)], _, rfl⟩
  let p2 : {p // ∃ w, reach w = p} := ⟨reach [((0 : Fin 1), true), ((0 : Fin 1), false)], _, rfl⟩
  have e1 : e p1 = e p0 - Pi.single 0 1 := he2 0 p0 p1 rfl
  have e2 : e p2 = e p1 + Pi.single 0 1 := he1 0 p1 p2 rfl
  have e20 : e p2 = e p0 := by rw [e2, e1]; abel
  have h20 : p2 = p0 := e.injective e20
  have h2 : (p2.1).2 = (p0.1).2 := by rw [h20]
  simp [p2, p0, reach, hop] at h2
  exact absurd h2 (by decide)

/-- **6. A world for the field's end on the place's own number, any number of rings:** at one point, one context
whose every ring is the held state H1. Every ring is held, and every ring's number there is not nought. -/
theorem a_world_meets_the_fields_end_with_every_ring_held_and_no_ring_nought (n : ℕ) :
    ∃ FF : Unit → FamilyN n, (∀ p, ∀ c ∈ FF p, ∀ k, held (c k)) ∧ ∀ p k, numN (tallyN (FF p)) k ≠ 0 := by
  refine ⟨fun _ => [fun _ => APFOccupant.HeldRing.H1], ?_, ?_⟩
  · intro p c hc k
    simp only [List.mem_singleton] at hc
    subst hc
    exact (APFOccupant.HeldRing.held_iff _).2 (Or.inl rfl)
  · intro p k h
    have r := (numN_parts (tallyN [fun _ => APFOccupant.HeldRing.H1]) k).1
    rw [h] at r
    simp [tallyN, waysN, APFOccupant.HeldRing.H1] at r

/-- **7. A world meets every hypothesis of the circle's end on one ring.** -/
theorem a_world_meets_the_circles_end_on_one_ring :
    ∃ (num : List (Unit × Bool) → GaussianInt) (turn : List (Unit × Bool) → Circle),
      num [] = 1 ∧ (∀ h w, num (h :: w) = num [h] * num w) ∧
      (∀ l, num [(l, false)] = star (num [(l, true)])) ∧
      num [((), true)] = numN threeWays 0 ∧
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) := by
  obtain ⟨num, turn, h1, h2, h3, h4, h5⟩ := APFPlace.TwoGaussianWorlds.a_world_meets_the_circles_end_on_the_two_gaussian_number
  refine ⟨num, turn, h1, h2, h3, ?_, h5⟩
  rw [h4, APFPlace.TwoGaussianEnds.three_held_ways_read_one_and_three_i, three_ways_read_one_and_three_i]

end APFOccupant.WorldsAtBasis35
