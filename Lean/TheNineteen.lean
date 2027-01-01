/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import WhatCanBeAsked
import WhatIsWrittenStays
import WhatIsDoneIsAnAlgebra

/-!
# The nineteen assumptions of Paper 13

The definitions are those of `TheAssumptions.lean`, the file of Paper 13. Each group of assumptions is stated here in
full for the strips, for the operations on them, or for an occupant of the foundation, and is proved by the name of the
theorem in another file. What is assumed is the content of `TheFoundation.lean`.

| | | For what it is proved | In the form of Paper 13 |
|---|---|---|---|
| R1 | budget | the strips; the page of the occupant | yes |
| R2 | smallest cost | the same | if the cost is the number of records |
| R3 | persistence | the strips; a course | during a course; over all steps of the occupant only if its page is constant |
| R4 | return | the strips; the occupant | yes |
| C1 to C4 | comparison | formal sums of configurations, compared by counting records, and the algebra of the processes | yes |
| E1, E3, E4 | negations, sums, sufficiency | the answers that can be obtained | yes, exactly |
| E2 | fractions | the same | exactly for rational fractions; to arbitrary accuracy for all |
| P1 | additivity | the formula for the relative frequency, on all effects | yes |
| P2, P3 | names, division | the relative frequency at each strip | for the amplitudes that runs have |
| D1 to D3 | pairs | operations on the two parts of one system with a strip for each pair | yes |
| K | copies | the map that leads to the state after an answer | yes |

These are statements about different objects, in the domain given in the table. No single occupant is shown to satisfy all
nineteen for its own steps and with exact values.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace TheNineteen
open Paper50 Paper50.InMarks OnThePage
open Paper13
open Minimal.Stages.Own (Asking shares NotAll)
open Classical

variable {n m : ℕ}

/-! ## Records (R1) to (R4) -/

/-- **For the strips.** `n` strips, with every operation that moves a strip or records a side. -/
theorem records_of_the_strips {k : ℕ} (σ : Fin k → Equiv.Perm (Fin (n + 1))) :
    Budget (Paper1.flat n 1) (fun P : Minimal.Page n => P.book) (2 * n) ∧ LeastCost (Paper1.flat n 1) (2 * n) 1 ∧
    Persistence (Paper1.crossed (m := k) σ) (fun P : Minimal.Page n => P.book) ∧ Return (Paper1.crossed (m := k) σ) fun P : Minimal.Page n => P.book :=
  Paper13.records_of_the_strips σ

/-- **For the occupant.** The number of questions answered yes on its page is bounded, each of them counts one, and
there is a way back from every step. -/
theorem records_of_the_occupant {O : Occupant} (W : AsWritten O) :
    (∃ C : ℝ, Budget (fun A : Finset ℕ => (A.card : ℝ)) O.page C ∧ LeastCost (fun A : Finset ℕ => (A.card : ℝ)) C 1) ∧ Return (steps O) O.page := by
  obtain ⟨C, h⟩ := a_budget O
  exact ⟨⟨C, h, the_count_has_a_least_cost C⟩, there_is_a_way_back W⟩

/-- **(R3), during a course.** Whatever is done and asked later, the page still shows the earlier answers, and nothing
is added to the earlier questions. -/
theorem a_record_stays {O : Occupant} (W : AsWritten O) {b : Course n} {q : Course m} (h : Later b q) (p : Proper q) {x : O.X} (d : O.Does q x) :
    ∃ w0 ∈ draw (act b), w0.yes ⊆ O.page x ∧ O.page x ∩ OneDrawing.ids (act b) = w0.yes := its_page_keeps_them W h p d

/-- **Persistence over all steps requires a constant page.** If (R3) holds for all steps of the occupant, its page
never changes. -/
theorem not_for_ever {O : Occupant} (W : AsWritten O) (h : Persistence (steps O) O.page) (x y : O.X) : O.page x = O.page y := OnThePage.not_for_ever W h x y

/-! ## Comparison (C1) to (C4) -/

theorem comparison (n : ℕ) : Comparison (compare n) ∧ Finiteness (compare n) ∧ Adjoints (compare n) (generated n) ∧ HasQuarterTurn (compare n) (generated n) := the_runs_compare n

/-- The comparison of two configurations is their overlap, which is a count of records. -/
theorem comparison_counts (e x : Config n) : compare n (Finsupp.single e 1) (Finsupp.single x 1) = overlap e x := compare_single e x

/-! ## Answers (E1) to (E4) -/

/-- **Exactly:** (E1), (E3) and (E4), and (E2) for rational fractions. -/
theorem answers_exactly (n : ℕ) : Negations {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} ∧ Sums {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} ∧
    Enough ⊤ {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} ∧
    ∀ E : Matrix (Fin n) (Fin n) ℂ, CanBeAsked E → ∀ t : ℚ, 0 ≤ t → t ≤ 1 → CanBeAsked ((t : ℂ) • E) :=
  ⟨negations, sums, enough, fun _ h t t0 t1 => rational_parts h t t0 t1⟩

/-- **To arbitrary accuracy:** all four. -/
theorem answers (n : ℕ) : (∀ E ∈ AsNear n, IsEffect ⊤ E) ∧ Negations (AsNear n) ∧ Parts (AsNear n) ∧ Sums (AsNear n) ∧ Enough ⊤ (AsNear n) := all_four_as_near_as_one_likes n

/-- Not exactly for every real fraction. -/
theorem not_every_part (n0 : 0 < n) : ¬ Parts {E : Matrix (Fin n) (Fin n) ℂ | CanBeAsked E} := OnThePage.not_every_part n0

/-! ## Chances (P1) to (P3) -/

/-- **(P1).** After a run there is one additive assignment of chances to all effects. For each question there is a
finite list of courses, and every occupant of the foundation that performs them again and again gives each answer of
this question as often as the assignment states. -/
theorem additive (x : Moments n) (x0 : NotAll x) : ∃ p : Matrix (Fin n) (Fin n) ℂ → ℝ, Additive ⊤ p ∧
    ∀ {m : ℕ} {T : Type} [DecidableEq T] [Fintype T] (A : Asking n m T), ∃ E : T → Matrix (Fin n) (Fin n) ℂ, (∀ o, CanBeAsked (E o)) ∧ ∑ o, E o = 1 ∧
      ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ q ∈ L, O.Again q.2) → O.Again (put A x) ∧
        ∀ o, FoundAmong O (put A x) (fun s => A.answer s = o) (p (E o)) := by
  refine ⟨chance x, chances_add x0, fun A => ?_⟩
  obtain ⟨E, c, one, h⟩ := every_answer_has_a_matrix A
  obtain ⟨L, f, l⟩ := every_answer A x x0
  exact ⟨E, c, one, L, f, fun O W P => ⟨(l O W P).1, fun o => h o x x0 ▸ (l O W P).2 o⟩⟩

/-- **(P2).** Let two runs have the same amplitudes at strips that are listed in a different order. For every occupant
that performs a certain finite list again and again, the system is found equally often at corresponding strips. -/
theorem names (e : Equiv.Perm (Fin n)) (x y : Moments n) (x0 : NotAll x) (h : ∀ k, y.amplitude k = x.amplitude (e k)) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ k, ∃ r : ℝ,
      O.Comes (whole Fin.val y) k.val r ∧ O.Comes (whole Fin.val x) (e k).val r := by
  have y0 : NotAll y := by
    obtain ⟨a, ha⟩ := x0
    exact ⟨e.symm a, by change y.amplitude _ ≠ 0; rw [h, Equiv.apply_symm_apply]; exact ha⟩
  obtain ⟨L, f, l⟩ := all_at_once [⟨n, x⟩, ⟨n, y⟩] (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  refine ⟨L, f, fun O W P k => ⟨shares x (e k), ?_, ?_⟩⟩
  · obtain ⟨ag, r⟩ := l O W P ⟨n, y⟩ (.tail _ (.head _))
    have := comes_rate (O := O) (whole Fin.val y) k.val ag
    rw [r k] at this
    have s : shares y k = shares x (e k) := by
      change normSq (y.amplitude k) / ∑ s, normSq (y.amplitude s) = normSq (x.amplitude (e k)) / ∑ s, normSq (x.amplitude s)
      simp only [h]; rw [Equiv.sum_comp e fun s => normSq (x.amplitude s)]
    rwa [s] at this
  · obtain ⟨ag, r⟩ := l O W P ⟨n, x⟩ (.head _)
    have := comes_rate (O := O) (whole Fin.val x) (e k).val ag
    rwa [r (e k)] at this

/-- **(P3).** Let the strip `i` of one run be replaced in another run by `d i` strips, whose squared amplitudes add up
to that of `i`. For every occupant that performs a certain finite list again and again, the system is found at `i` as
often as at all of them together. -/
theorem division (d : Fin n → ℕ) (x : Moments n) (y : Moments (∑ i, d i)) (x0 : NotAll x)
    (h : ∀ i, ∑ k, normSq (y.amplitude (finSigmaFinEquiv ⟨i, k⟩)) = normSq (x.amplitude i)) :
    ∃ L : List (Σ n, Course n), Fair L ∧ ∀ O : Occupant, AsWritten O → (∀ p ∈ L, O.Again p.2) → ∀ i, ∃ r : Fin (d i) → ℝ,
      (∀ k, O.Comes (whole Fin.val y) (finSigmaFinEquiv ⟨i, k⟩ : Fin (∑ i, d i)).val (r k)) ∧ O.Comes (whole Fin.val x) i.val (∑ k, r k) := by
  have tot : ∑ s, normSq (y.amplitude s) = ∑ i, normSq (x.amplitude i) := by
    rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => h i
  have y0 : NotAll y := by
    by_contra no
    have z : ∀ s, y.amplitude s = 0 := fun s => by by_contra q; exact no ⟨s, q⟩
    obtain ⟨a, ha⟩ := x0
    have := h a
    simp only [z, map_zero, Finset.sum_const_zero] at this
    exact ha (normSq_eq_zero.1 this.symm)
  obtain ⟨L, f, l⟩ := all_at_once [⟨n, x⟩, ⟨_, y⟩] (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption)
  refine ⟨L, f, fun O W P i => ⟨fun k => shares y (finSigmaFinEquiv ⟨i, k⟩), fun k => ?_, ?_⟩⟩
  · obtain ⟨ag, r⟩ := l O W P ⟨_, y⟩ (.tail _ (.head _))
    have := comes_rate (O := O) (whole Fin.val y) (finSigmaFinEquiv ⟨i, k⟩ : Fin (∑ i, d i)).val ag
    rwa [r _] at this
  · obtain ⟨ag, r⟩ := l O W P ⟨n, x⟩ (.head _)
    have := comes_rate (O := O) (whole Fin.val x) i.val ag
    rw [r i] at this
    have s : shares x i = ∑ k, shares y (finSigmaFinEquiv ⟨i, k⟩) := by
      change normSq (x.amplitude i) / ∑ s, normSq (x.amplitude s) = ∑ k, normSq (y.amplitude (finSigmaFinEquiv ⟨i, k⟩)) / ∑ s, normSq (y.amplitude s)
      rw [← Finset.sum_div, h, tot]
    rwa [s] at this

/-! ## Pairs (D1) to (D3) and copies (K) -/

theorem pairs (a b : ℕ) : PartsCommute (ofTheFirst a b) (ofTheSecond a b) ∧ OneTurn (ofTheFirst a b) (ofTheSecond a b) ∧ MakeThePair (ofTheFirst a b) (ofTheSecond a b) := the_pair a b

theorem copies {T : Type} [DecidableEq T] [Fintype T] (A : Asking n m T) (J : Finset T) : Copies (carried fun o : J => leaves A o) := beside_a_copy A J

/-! ## Two consequences, by the theorems of Papers 5 and 13 -/

/-- **Complex matrices.** Formal sums of configurations, compared by counting records, are vectors of complex numbers
compared by the real part of their inner product, and the algebra of the processes consists of complex matrices. The
number `i` is one step of every strip. It is not assumed. -/
theorem so_complex_matrices (n : ℕ) : ByComplexMatrices (compare n) (generated n) := (comparison_group _ _).1 (comparison n)

/-- **A density matrix.** After a run there is a positive matrix of trace one from which the chance of every effect is
obtained. -/
theorem so_one_density_matrix (x : Moments n) (x0 : NotAll x) : ∃ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∀ E, IsEffect ⊤ E → chance x E = (ρ * E).trace.re := by
  obtain ⟨ρ, -, h1, h2, h3⟩ := (additive_group ⊤ (chance x)).1 (chances_add x0)
  exact ⟨ρ, h1, h2, h3⟩

end TheNineteen

#print axioms TheNineteen.records_of_the_strips
#print axioms TheNineteen.records_of_the_occupant
#print axioms TheNineteen.a_record_stays
#print axioms TheNineteen.not_for_ever
#print axioms TheNineteen.comparison
#print axioms TheNineteen.comparison_counts
#print axioms TheNineteen.answers_exactly
#print axioms TheNineteen.answers
#print axioms TheNineteen.not_every_part
#print axioms TheNineteen.additive
#print axioms TheNineteen.names
#print axioms TheNineteen.division
#print axioms TheNineteen.pairs
#print axioms TheNineteen.copies
#print axioms TheNineteen.so_complex_matrices
#print axioms TheNineteen.so_one_density_matrix
