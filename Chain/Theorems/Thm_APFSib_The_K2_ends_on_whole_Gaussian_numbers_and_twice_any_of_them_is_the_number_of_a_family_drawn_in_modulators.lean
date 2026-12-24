/-
name: APFSib_The_K2_ends_on_whole_Gaussian_numbers_and_twice_any_of_them_is_the_number_of_a_family_drawn_in_modulators
title: The K2 ends on whole Gaussian numbers, and twice any of them is the number of a family drawn in modulators
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-23, on the author's "You take 8" (22:00) and record 278 (22:58). After Sib's trial of 22:14 (MSG 687) and Auditor 318 and 319. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. twice_any_number_is_a_familys: twice any list of whole Gaussian numbers, one for each ring, is the number of a list of contexts drawn in modulators.
 2. the_K2_ends_on_numbers_of_drawn_families: the K2 ends on tallies with clause 5, word for word, but that the list of numbers is written out where it had a name; and 1 beside it.
note: The scope, in the words the author approved (record 278, Auditor 318): "We work in a fragment built from Spencer-Brown's eight-mark modulators. At each occupied width we put
 the data rings beside a reference ring, start them settled and let each settle again after crossing its input. We read gates 3 and 7 against the reference. We use the holds of
 record 193 and the admission and price conditions of B06. This describes the example we use. We make no claim that every context or link has this form."
 In 1 the list may repeat a drawing. Nothing is claimed there of finite sets with no member repeated.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_One_drawing_one_number_a_familys_number_and_the_circles_end_are_said_of_contexts_drawn_in_modulators
import Theorems.Thm_APFSib_the_K2_ends_on_tallies_with_clause_5_beside_them_offered_in_place_of_row_918s_end

set_option autoImplicit false

namespace APFSib.OnMarks

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1FromTheTable

open APFOccupant.RingWordsSpread APFSib.K2Readout APFSib.K2OnTallies APFSib.ClauseFiveOnTheSector APFSib.ClauseFiveNullIdeal Matrix APFBuilder.OccupantRebuilt APFSib.K1Experiments

open scoped ComplexOrder

variable {n : ℕ}

theorem reached_add {v w : Fin n → ℂ} : Reached v → Reached w → Reached (v + w) := by
  rintro ⟨F, rfl⟩ ⟨G, rfl⟩; exact ⟨F ++ G, by simp [famNum]⟩

theorem reached_none : Reached (0 : Fin n → ℂ) := ⟨[], by simp [famNum]⟩

theorem reached_nsmul {v : Fin n → ℂ} (h : Reached v) : ∀ k : ℕ, Reached (k • v)
  | 0 => by simpa using reached_none
  | k + 1 => by rw [succ_nsmul]; exact reached_add (reached_nsmul h k) h

theorem every_output_list_is_drawn (o : Outs n) : ∃ x : DrawnCtx n, outsAt x = o := by
  choose z h0 h1 using fun r => every_two_outputs_are_met (o (r, false)) (o (r, true))
  exact ⟨z, funext fun p => by obtain ⟨r, b⟩ := p; cases b; exacts [h0 r, h1 r]⟩

/-- two contexts that agree on one ring and are opposite on every other: twice that ring's part, and nought elsewhere -/
theorem on_one_ring (k : Fin n) (a b : Bool) : Reached (Pi.single k (2 * ph a b)) := by
  obtain ⟨x, hx⟩ := every_output_list_is_drawn (n := n) fun p => if p.1 = k then (if p.2 then b else a) else false
  obtain ⟨y, hy⟩ := every_output_list_is_drawn (n := n) fun p => if p.1 = k then (if p.2 then b else a) else true
  refine ⟨[x, y], funext fun r => ?_⟩
  simp only [List.map_cons, List.map_nil, hx, hy, famNum, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, phases]
  by_cases h : r = k
  · subst h; simp; ring
  · simp [h, ph]

theorem whole_times (k : Fin n) (c : ℂ) (h : Reached (Pi.single k c)) (h' : Reached (Pi.single k (-c))) (z : ℤ) : Reached (Pi.single k ((z : ℂ) * c)) := by
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · have := reached_nsmul h m
    rwa [← Pi.single_smul, nsmul_eq_mul] at this
  · have := reached_nsmul h' m
    rwa [← Pi.single_smul, nsmul_eq_mul, show (m : ℂ) * -c = ((-(m : ℤ) : ℤ) : ℂ) * c by push_cast; ring] at this

/-- **1.** -/
theorem twice_any_number_is_a_familys (x : Fin n → GaussianInt) : ∃ F : List (DrawnCtx n), famNum (F.map outsAt) = fun r => 2 * ((x r : GaussianInt) : ℂ) := by
  have one : ∀ k : Fin n, Reached (Pi.single k (2 * ((x k : GaussianInt) : ℂ))) := fun k => by
    have p1 := on_one_ring k false false
    have m1 := on_one_ring k true true
    have pi := on_one_ring k false true
    have mi := on_one_ring k true false
    have a := whole_times k (2 * ph false false) p1 (by convert m1 using 2; simp [ph]) (x k).re
    have b := whole_times k (2 * ph true false) mi (by convert pi using 2; simp [ph]) (x k).im
    have s := reached_add a b
    have q : ((x k).re : ℂ) * (2 * ph false false) + ((x k).im : ℂ) * (2 * ph true false) = 2 * ((x k : GaussianInt) : ℂ) := by
      rw [GaussianInt.toComplex_def]; simp [ph]; ring
    rwa [← Pi.single_add, q] at s
  have all : ∀ s : Finset (Fin n), Reached (∑ k ∈ s, Pi.single k (2 * ((x k : GaussianInt) : ℂ))) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using reached_none
    | insert k s hk ih => rw [Finset.sum_insert hk]; exact reached_add (one k) ih
  have := all Finset.univ
  rwa [Finset.univ_sum_single] at this

/-- **2.** -/
theorem the_K2_ends_on_numbers_of_drawn_families (hn : 0 < n) :
    (∀ x : Fin n → GaussianInt, ∃ F : List (DrawnCtx n), famNum (F.map outsAt) = fun r => 2 * ((x r : GaussianInt) : ℂ)) ∧
    ((((∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
      (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (ractZ (n := n)))) ∧
      (∀ w : List (RMove n), (ractZ w)ᴴ = ractZ (rwalkBack w)) ∧
      (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E)) ∧
    (∀ w w' : List (RMove n), (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ↔
      ∃ c : GaussianInt, star c * c = 1 ∧ ractZ w = c • ractZ w') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readZ x E = sizeZ x) → E = 1) ∧
    (∀ x : Fin n → GaussianInt, x ≠ 0 → readQ x 1 = 1) ∧
    (∀ (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ),
      ∀ x : Fin n → GaussianInt, readZ ((⟨0, 1⟩ : GaussianInt) • x) E = t ↔ readZ x E = t) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt,
      (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) →
      (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef) ∧
    (∀ (s : Finset ℕ) (E : ℕ → Matrix (Fin n) (Fin n) GaussianInt), (∀ k ∈ s, (E k)ᴴ = E k) →
      ∑ k ∈ s, E k = 1 → (∀ k ∈ s, ∀ x, 0 ≤ readZ x (E k)) →
      ∀ k ∈ s, ((E k).map GaussianInt.toComplex).PosSemidef ∧
        ((1 - E k).map GaussianInt.toComplex).PosSemidef)) ∧
    -- clause 5, any preparations and readouts
    (∀ (X0 : Set (Fin n → GaussianInt)) (E0 : Set (Matrix (Fin n) (Fin n) GaussianInt)) (w w' : List (RMove n)),
      (∀ s p, ∀ x ∈ X0, ∀ E ∈ E0, readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ (s ++ w' ++ p) *ᵥ x) E) →
      ∀ a b : List (RMove n), ∀ s p, ∀ x ∈ X0, ∀ E ∈ E0,
        readZ (ractZ (s ++ (a ++ w ++ b) ++ p) *ᵥ x) E = readZ (ractZ (s ++ (a ++ w' ++ b) ++ p) *ᵥ x) E) ∧
    -- clause 5, any two-ended scores
    (∀ (X0 Y0 : Set (Fin n → GaussianInt)) (w w' : List (RMove n)),
      (∀ s p, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ x y (ractZ (s ++ w' ++ p))) →
      ∀ a b : List (RMove n), ∀ s p, ∀ x ∈ X0, ∀ y ∈ Y0,
        scoreZ x y (ractZ (s ++ (a ++ w ++ b) ++ p)) = scoreZ x y (ractZ (s ++ (a ++ w' ++ b) ++ p))) ∧
    -- reflected: every number and effect gives row 918's relation; every two-ended score gives equal maps
    (∀ w w' : List (RMove n),
      (∀ s p (x : Fin n → GaussianInt) E, readZ (ractZ (s ++ w ++ p) *ᵥ x) E = readZ (ractZ (s ++ w' ++ p) *ᵥ x) E) ↔
        ∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧
    (∀ w w' : List (RMove n),
      (∀ s p (x y : Fin n → GaussianInt), scoreZ x y (ractZ (s ++ w ++ p)) = scoreZ x y (ractZ (s ++ w' ++ p))) ↔
        ractZ w = ractZ w') ∧
    -- the null ideal on row 918's relation
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt,
      X ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n),
        (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} ↔
      ∃ Y ∈ Submodule.span ℤ (Set.range (ractZ (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y)) :=
  ⟨twice_any_number_is_a_familys, ⟨⟨the_K2_readout_end_on_tallies, two_runs_told_apart_on_tallies hn, the_certain_effect_on_tallies_is_the_unit, the_unit_reads_every_number_as_one,
      fun E t x => by rw [readZ_smul, show (⟨0, 1⟩ : GaussianInt).norm = 1 by decide, one_mul],
      states_on_tallies_determine_the_order, effect_soundness_on_tallies, fun s E hE hsum hpos => measurement_soundness_on_tallies s E hE hsum hpos⟩,
    fun X0 E0 w w' h a b => clause_5_for_any_preparations_and_readouts X0 E0 w w' h a b,
    fun X0 Y0 w w' h a b => clause_5_for_any_two_ended_scores X0 Y0 w w' h a b,
    with_every_number_and_effect_the_completed_experiments_give_row_918s_relation,
    with_every_two_ended_score_the_runs_are_equal_maps,
    fun X => ⟨every_difference_of_equivalent_runs_is_one_minus_i_times_the_runs_span hn X,
      fun ⟨Y, hY, e⟩ => e ▸ one_minus_i_times_the_runs_span_is_a_difference_of_equivalent_runs Y hY⟩⟩⟩

end APFSib.OnMarks
