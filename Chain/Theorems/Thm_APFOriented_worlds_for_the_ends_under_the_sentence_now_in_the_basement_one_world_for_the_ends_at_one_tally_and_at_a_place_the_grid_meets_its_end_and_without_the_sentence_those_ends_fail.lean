/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOriented_worlds_for_the_ends_under_the_sentence_now_in_the_basement_one_world_for_the_ends_at_one_tally_and_at_a_place_the_grid_meets_its_end_and_without_the_sentence_those_ends_fail
title: Worlds for the ends under the sentence now in the basement: one world for the ends at one tally and at a place,
 the grid meets its end, and without the sentence those ends fail
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; the sentence these ends use, installed at
 FOUNDATION_INPUTS 2026-12-09.1, is taken here only as a hypothesis)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 09:38 Pacific: "proceed", answering this seat's reply that
 named the ends restated under the sentence as next. Imported: row 517 (the sentence at runs, statement 5, and the
 grid's end with it, statement 7); row 519 (the end at one tally under the sentence, statement 2); row 522 (one number
 exactly when one oriented multiplicity, statement 4; the end at a place under the sentence, statement 5). Built after
 the companion of the six ends (for each end a world meets all its hypotheses), statement 1, and row 523, statement 2.
status: PROVED. No definition is added. Every world is written out in its statement.
statement: in words.
 1. One world meets both hypotheses of the end at one tally (row 519, statement 2) and of the end at a place (row 522,
    statement 5), which are the same two: B01, and that every record reads a family only through its ways' oriented
    multiplicity. Its objects are the numbers: two families are one object exactly when they hold one number.
 2. The grid of any number of axes meets every hypothesis of the grid's end with the sentence at runs (row 517,
    statement 7) together: B01, ruling A, call 5, the sentence at runs, and that no run with a count other than
    nought comes back.
 3. Without the sentence those two ends fail: a world meets B01 in which two families of one tally, and so of one
    number, are two objects.
note: So none of the ends restated under the sentence is empty, and at the ends at one tally and at a place the sentence
 is needed: B01 alone does not give them. WHAT IT DOES NOT SHOW. That these are the worlds of record. That any
 hypothesis is true of the world. That the open condition of record 108 holds: statement 2 says only that the grid
 meets it. That the sentence follows from the calculus (row 517, statement 9 shows calling fails it). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPlace_the_ends_on_the_two_Gaussian_number_the_members_sum_the_end_at_a_place_the_field_turned_by_i_on_each_heading_said_of_the_places_own_number_and_the_circle
import Theorems.Thm_APFOriented_where_every_record_of_a_family_reads_it_only_through_the_oriented_multiplicity_of_its_ways_the_ends_at_one_tally_and_one_number_hold_with_no_counts_and_no_reversal_premise
import Theorems.Thm_APFOriented_the_oriented_multiplicity_test_at_counts_the_sentence_is_the_reversal_premise_at_runs_it_gives_call_4_calling_and_crossing_fail_it_and_it_must_be_scoped

set_option autoImplicit false

namespace APFOriented.WorldsUnderTheSentence

open APFPlace.TwoGaussian APFPlace.TwoGaussianEnds APFOriented APFOriented.Test APFSib.UnitWays APFOne.FamilyOnTheRing

/-- **1. One world for the ends at one tally and at a place under the sentence, with the objects the numbers.** Each
record reads one part of a family's number. B01 holds; every record reads a family only through its ways' oriented
multiplicity; two families are one object exactly when they hold one number. -/
theorem one_world_meets_the_ends_at_one_tally_and_at_a_place_under_the_sentence :
    ∃ (obj : Family → GaussianInt × GaussianInt) (ρ : Fin 4 × ℤ → GaussianInt × GaussianInt → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      (∀ k fam fam', omult oppU (tallyOf fam) = omult oppU (tallyOf fam') → ρ k (obj fam) = ρ k (obj fam')) ∧
      ∀ fam fam', obj fam = obj fam' ↔ numG (tallyOf fam) = numG (tallyOf fam') := by
  let comp : Fin 4 → GaussianInt × GaussianInt → ℤ := fun i o =>
    if i = 0 then o.1.re else if i = 1 then o.1.im else if i = 2 then o.2.re else o.2.im
  refine ⟨fun fam => numG (tallyOf fam), fun k o => decide (comp k.1 o = k.2), ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro o o' h
    have e : ∀ i : Fin 4, comp i o = comp i o' := fun i => by
      have := h (i, comp i o)
      simp only [decide_true, eq_comm (a := true), decide_eq_true_eq] at this
      exact this.symm
    refine Prod.ext (Zsqrtd.ext ?_ ?_) (Zsqrtd.ext ?_ ?_)
    · simpa [comp] using e 0
    · simpa [comp] using e 1
    · simpa [comp] using e 2
    · simpa [comp] using e 3
  · intro k fam fam' h
    have e : numG (tallyOf fam) = numG (tallyOf fam') := (one_number_exactly_when_one_oriented_multiplicity _ _).2 h
    show decide (comp k.1 (numG (tallyOf fam)) = k.2) = decide (comp k.1 (numG (tallyOf fam')) = k.2)
    rw [e]

/-- **2. The grid of `d` axes meets every hypothesis of the grid's end with the sentence at runs together**, the open
condition of record 108 among them. -/
theorem the_grid_meets_every_hypothesis_of_the_grids_end_under_the_sentence (d : ℕ) :
    ∃ (hop : Fin d × Bool → (Fin d → ℤ) → (Fin d → ℤ)) (reach : List (Fin d × Bool) → (Fin d → ℤ))
      (cnt : List (Fin d × Bool) → Fin d → ℤ) (ρ : (Fin d → ℤ) → (Fin d → ℤ) → Bool) (ctx : (Fin d → ℤ) → Unit),
      reach [] = 0 ∧ (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p, ∃ w, reach w = p) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧
      (∀ p q, ctx p = ctx q) ∧
      (∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → ρ k (reach w) = ρ k (reach w')) ∧
      (∀ w, reach w = 0 → cnt w = 0) := by
  let hop : Fin d × Bool → (Fin d → ℤ) → (Fin d → ℤ) :=
    fun h p => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + p
  let reach : List (Fin d × Bool) → (Fin d → ℤ) := fun w => w.foldr hop 0
  have hom : ∀ w i, reach w i = omult hopBack (runDrawing w) (i, true) :=
    fun w i => a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing reach rfl (fun _ _ => rfl) w i
  refine ⟨hop, reach, reach, fun k p => decide (p = k), fun _ => (), rfl, fun _ _ => rfl, rfl, fun _ _ => rfl,
    fun p => APFPaper6.GridFromRecords.every_whole_point_is_the_count_of_some_run reach rfl (fun _ _ => rfl) p,
    fun p q hpq => by simpa [eq_comm] using hpq q, fun _ _ => rfl, ?_, fun _ hw => hw⟩
  intro k w w' h
  have e : reach w = reach w' := funext fun i => by rw [hom w i, hom w' i, h]
  rw [e]

/-- **3. Without the sentence, the ends at one tally and at a place fail.** With the objects the families themselves
and every record asking whether an object is a given family, B01 holds. Two contexts that differ only in the first
ring's side, taken in the two orders, give two families that hold one tally, and so one number, and are two objects. -/
theorem without_the_sentence_two_families_of_one_tally_and_one_number_can_be_two_objects :
    ∃ (obj : Family → Family) (ρ : Family → Family → Bool),
      (∀ o o', (∀ k, ρ k o = ρ k o') → o = o') ∧
      ∃ fam fam' : Family, tallyOf fam = tallyOf fam' ∧ numG (tallyOf fam) = numG (tallyOf fam') ∧
        obj fam ≠ obj fam' := by
  let a : Ctx2 := ((true, fun _ => false), (true, fun _ => false))
  let b : Ctx2 := ((false, fun _ => false), (true, fun _ => false))
  have ht : tallyOf [a, b] = tallyOf [b, a] := by
    simp only [tallyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact add_comm _ _
  refine ⟨id, fun k o => decide (o = k), fun o o' h => ?_, [a, b], [b, a], ht, by rw [ht], ?_⟩
  · simpa using h o'
  · intro e
    have h1 : a = b := (List.cons.inj e).1
    have h2 : a.1.1 = b.1.1 := by rw [h1]
    exact Bool.noConfusion h2

end APFOriented.WorldsUnderTheSentence
