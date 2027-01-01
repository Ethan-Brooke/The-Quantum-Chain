/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses1
import Mathlib.Tactic.Module

/-!
**The chain's K2, clause by clause, on the minimal page.**

The names of the clauses are the chain's own. Two changes of dress. The price of an output is one. And a family's number is the chain's times one fixed number, which no share sees.
-/

set_option autoImplicit false

open Matrix hiding vec
open Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root size_nonneg size_zero sum_of_units)

variable [Movers] {k m n : ℕ}

/-! ## 1. Counts, forms and shares, as the chain has them -/

omit [Movers] in
theorem one_add_I : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
/-- everything marked -/
def full : Reading n := fun _ => (true, true)

omit [Movers] in
theorem num_one (x : Reading n) : num [x] = vec x := by simp [num]
theorem tell (A B : Matrix (Fin n) (Fin n) ℂ) (h : ∀ e x : Reading n, (star (vec e) ⬝ᵥ A *ᵥ vec x).re = (star (vec e) ⬝ᵥ B *ᵥ vec x).re) : A = B := by
  refine mat_ext_vec A B fun x => tests_tell _ _ fun E => ?_
  induction E with
  | nil => simp [num]
  | cons e E ih => simp only [num, List.map_cons, List.sum_cons, star_add, add_dotProduct, add_re] at ih ⊢; rw [ih, h]
theorem told_apart (S S' : Merged n) : (∀ E F, scores E S F = scores E S' F) ↔ mat S = mat S' := (runs n).told S S'
theorem mat_nil : mat ([] : Merged n) = 0 := by simp [mat]
theorem mat_cons (u : Run n) (S : Merged n) : mat (u :: S) = mat1 u + mat S := by simp [mat]
omit [Movers] in
theorem num_re (F : Fam n) (r : Fin n) : (num F r).re = count F (r, false) := by rw [number_and_counts]; simp
omit [Movers] in
theorem num_im (F : Fam n) (r : Fin n) : (num F r).im = count F (r, true) := by rw [number_and_counts]; simp

/-- a run back for each run -/
noncomputable def goBack (u : Run n) : Run n := ((runs n).back u).choose
theorem goBack_does (u : Run n) (x : Reading n) : run (goBack u) (run u x) = x ∧ run u (run (goBack u) x) = x := ((runs n).back u).choose_spec.1 x
theorem goBack_is (u : Run n) : mat1 (goBack u) = (mat1 u)ᴴ := ((runs n).back u).choose_spec.2

/-! ### Lines and the book -/

omit [Movers] in
theorem told_against (r : Place) (p : Place) : ∃ x, told r x = p := by revert r p; decide

/-- lines leave every blank book blank exactly when none of them tries an output -/
theorem draws_nothing_iff (w : List (Line n (Movers.many (n + 1)))) : (∀ P : Page n, P.book = ∅ → (left w P).book = ∅) ↔ ∀ ℓ ∈ w, ∃ s, ℓ = .hold s := by
  induction w with
  | nil => simp [left]
  | cons ℓ w ih =>
    have back : ∀ s : Step (n + 1) (Movers.many (n + 1)), ∀ x, ∃ y, step (Movers.mv (n + 1)) s y = x := fun s x => by
      obtain ⟨k, hk⟩ := a_step_comes_home (Movers.mv (n + 1)) s
      exact ⟨(step (Movers.mv (n + 1)) s)^[k] x, (Function.iterate_succ_apply' (step (Movers.mv (n + 1)) s) k x).symm.trans ((Function.iterate_succ_apply (step (Movers.mv (n + 1)) s) k x).trans (hk x))⟩
    have go : ∀ (s : Step (n + 1) (Movers.many (n + 1))) (P : Page n), P.book = ∅ → left (.hold s :: w) P = left w { P with ring := step (Movers.mv (n + 1)) s P.ring } := fun s P h => by
      rw [left, run_cons, show cross (Movers.mv (n + 1)) (.hold s) P = { P with ring := step (Movers.mv (n + 1)) s P.ring } from if_neg (by rw [h]; exact nothing_is_stopped _ _)]; rfl
    constructor
    · intro h
      have holds : ∃ s, ℓ = .hold s := by
        cases ℓ with
        | hold s => exact ⟨s, rfl⟩
        | record o =>
          exfalso
          let Q : Page n := blank fun _ => (true, true)
          have sh : Q.shows o = true := by rw [Page.shows, blank_reads]; cases o.2 <;> rfl
          have e : cross (Movers.mv (n + 1)) (.record o) Q = { Q with book := insert o Q.book } := by
            rw [show cross (Movers.mv (n + 1)) (.record o) Q = if Q.shows o then { Q with book := insert o Q.book } else Q from if_neg fun h => h, if_pos sh]
          have sub := the_book_only_grows (Movers.mv (n + 1)) w (cross (Movers.mv (n + 1)) (.record o) Q)
          have blankly := h Q rfl
          rw [left, run_cons] at blankly
          rw [blankly, e] at sub
          exact absurd (sub (Finset.mem_insert_self o _)) (Finset.notMem_empty o)
      obtain ⟨s, rfl⟩ := holds
      intro ℓ' hℓ
      rcases List.mem_cons.1 hℓ with rfl | hℓ
      · exact ⟨s, rfl⟩
      · refine ih.1 (fun P hP => ?_) ℓ' hℓ
        obtain ⟨y, hy⟩ := back s P.ring
        have := h { P with ring := y } hP
        rw [go s { P with ring := y } hP] at this; simp only [hy] at this; exact this
    · intro h P hP
      obtain ⟨s, rfl⟩ := h ℓ List.mem_cons_self
      rw [go s P hP]; exact ih.2 (fun ℓ' hℓ => h ℓ' (List.mem_cons_of_mem _ hℓ)) _ hP

/-- two runs do the same exactly when whatever lines follow go after the one as after the other, and leave the same reading and the same book -/
theorem alike_after (u v : Run n) : (∀ x, run u x = run v x) ↔ ∀ (w : List (Line n (Movers.many (n + 1)))) (P : Page n), P.book = ∅ →
    (Goes ((linesFor u).map .hold ++ w) P ↔ Goes ((linesFor v).map .hold ++ w) P) ∧ (left ((linesFor u).map .hold ++ w) P).reads = (left ((linesFor v).map .hold ++ w) P).reads ∧
      (left ((linesFor u).map .hold ++ w) P).book = (left ((linesFor v).map .hold ++ w) P).book := by
  constructor
  · intro h w P hP
    obtain ⟨a, b⟩ := linesFor_do u P hP; obtain ⟨c, d⟩ := linesFor_do v P hP
    obtain ⟨e, f, g⟩ := goes_by_what_is_read w _ _ (a.trans ((h _).trans c.symm)) (b.trans d.symm)
    rw [goes_append, goes_append, left_append, left_append]
    exact ⟨and_congr (iff_of_true (goes_holds _ P hP) (goes_holds _ P hP)) g, e, f⟩
  · intro h x
    have := (h [] (blank x) rfl).2.1
    rw [List.append_nil, List.append_nil, (linesFor_do u _ rfl).1, (linesFor_do v _ rfl).1, blank_reads] at this; exact this

/-- the form that scores are read off by -/
noncomputable def form (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := (star y ⬝ᵥ M *ᵥ x).re / 2

/-- a family's own state, read on a matrix -/
noncomputable def stateOf (F : Fam n) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := (star (num F) ⬝ᵥ M *ᵥ num F).re / (star (num F) ⬝ᵥ num F).re

theorem size_pos {F : Fam n} (h : num F ≠ 0) : 0 < (star (num F) ⬝ᵥ num F).re :=
  lt_of_le_of_ne (by rw [size_nonneg]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _) fun h0 => h ((size_zero _).mp h0.symm)

/-- families kept apart, taken together: the mean of their states, and of their densities, each made whole by itself -/
noncomputable def stateMany (L : List (Fam n)) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := (1 / L.length : ℝ) * (L.map fun F => stateOf F M).sum
noncomputable def densityMany (L : List (Fam n)) : Matrix (Fin n) (Fin n) ℂ := (1 / L.length : ℝ) • (L.map fun F => density [F]).sum

theorem state_trace (F : Fam n) (X : Matrix (Fin n) (Fin n) ℂ) : stateOf F X = (density [F] * X).trace.re := by
  have r : raw [F] = vecMulVec (num F) (star (num F)) := by simp [raw]
  have t : (raw [F]).trace = ((star (num F) ⬝ᵥ num F).re : ℂ) := by
    rw [r, trace_vecMulVec, dotProduct_comm]; exact Complex.ext (by simp) (by simp [dotProduct, mul_comm])
  rw [density, Matrix.smul_mul, trace_smul, t, ← ofReal_inv, smul_eq_mul, re_ofReal_mul, r, vecMulVec_mul, trace_vecMulVec, dotProduct_comm (num F) (star (num F) ᵥ* _), ← dotProduct_mulVec, stateOf, div_eq_inv_mul]

theorem many_trace (L : List (Fam n)) (h : ∀ F ∈ L, num F ≠ 0) (X : Matrix (Fin n) (Fin n) ℂ) : stateMany L X = (densityMany L * X).trace.re := by
  have : (L.map fun F => stateOf F X).sum = ((L.map fun F => density [F]).sum * X).trace.re := by
    induction L with
    | nil => simp
    | cons F L ih => rw [List.map_cons, List.sum_cons, ih fun G hG => h G (by simp [hG]), state_trace F, List.map_cons, List.sum_cons, Matrix.add_mul, trace_add, add_re]
  rw [stateMany, this, densityMany, Matrix.smul_mul, trace_smul, real_smul, re_ofReal_mul]

theorem many_is (L : List (Fam n)) (hL : L ≠ []) (h : ∀ F ∈ L, num F ≠ 0) : (densityMany L).PosSemidef ∧ (densityMany L).trace = 1 := by
  have one : ∀ F ∈ L, (density [F]).PosSemidef ∧ (density [F]).trace = 1 := fun F hF => density_is ⟨F, by simp, h F hF⟩
  have pos : ∀ L : List (Fam n), (∀ F ∈ L, (density [F]).PosSemidef ∧ (density [F]).trace = 1) → ((L.map fun F => density [F]).sum).PosSemidef ∧ ((L.map fun F => density [F]).sum).trace = L.length := fun L => by
    induction L with
    | nil => intro _; exact ⟨PosSemidef.zero, by simp⟩
    | cons F L ih =>
      intro h
      obtain ⟨a, b⟩ := ih fun G hG => h G (by simp [hG]); obtain ⟨c, d⟩ := h F (by simp)
      exact ⟨by rw [List.map_cons, List.sum_cons]; exact c.add a, by rw [List.map_cons, List.sum_cons, trace_add, b, d, List.length_cons]; push_cast; ring⟩
  obtain ⟨a, b⟩ := pos L one
  have ne : (L.length : ℂ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hL).ne'
  refine ⟨?_, ?_⟩
  · rw [densityMany, show ((1 / L.length : ℝ) • (L.map fun F => density [F]).sum) = ((1 / L.length : ℝ) : ℂ) • (L.map fun F => density [F]).sum by ext; simp]
    exact a.smul (Complex.zero_le_real.mpr (by positivity))
  · rw [densityMany, trace_smul, b, real_smul]; push_cast; field_simp

/-- `stateOf`, as a map that adds up -/
noncomputable def stateMap (F : Fam n) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun := stateOf F
  map_add' A B := by simp only [stateOf, add_mulVec, dotProduct_add, add_re, add_div]
  map_smul' c A := by simp only [stateOf, smul_mulVec, dotProduct_smul, real_smul, re_ofReal_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

/-- first `U`, then `S`, then `V`, each merged -/
def through (V S U : Merged n) : Merged n := V.flatMap fun v => S.flatMap fun w => U.map fun u => (((u ++ w)) ++ v)

/-- **runs merged that nothing tells apart,** whatever is done before, whatever is done after, and whatever is asked -/
def Same (S S' : Merged n) : Prop := ∀ (V U : Merged n) (E F : Fam n), scores E (through V S U) F = scores E (through V S' U) F

/-- the effect that a question is -/
noncomputable def effect (L : ℕ) (S : Merged n) : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℝ) • 1 + (1 / (4 * (L : ℝ))) • (mat S + (mat S)ᴴ)

/-- runs merged, as a formal sum -/
noncomputable def formal (S : Merged n) : Run n →₀ ℝ := (S.map fun u => Finsupp.single u 1).sum

/-- the formal sums made of runs merged that nothing tells apart, one less the other -/
noncomputable def null (n : ℕ) : Submodule ℝ (Run n →₀ ℝ) := Submodule.span ℝ {X | ∃ S S', Same S S' ∧ X = formal S - formal S'}

theorem mat_flatMap {α : Type} (L : List α) (f : α → Merged n) : mat (L.flatMap f) = (L.map fun a => mat (f a)).sum := by
  induction L with
  | nil => simp [mat]
  | cons a L ih => rw [List.flatMap_cons, mat_append, ih]; simp

theorem mat_through (V S U : Merged n) : mat (through V S U) = mat V * mat S * mat U := by
  have one : ∀ v w, mat (U.map fun u => (((u ++ w)) ++ v)) = mat1 v * mat1 w * mat U := fun v w => by
    simp only [mat, List.map_map, Function.comp_def, mat1_append, ← Matrix.mul_assoc]; rw [List.sum_map_mul_left]
  have two : ∀ v, mat (S.flatMap fun w => U.map fun u => (((u ++ w)) ++ v)) = mat1 v * mat S * mat U := fun v => by
    rw [mat_flatMap]; simp only [one, Matrix.mul_assoc]
    rw [List.sum_map_mul_left, List.sum_map_mul_right]; simp [mat]
  rw [through, mat_flatMap]; simp only [two, Matrix.mul_assoc]
  rw [List.sum_map_mul_right]; simp [mat]

/-- **runs merged that nothing tells apart are those with one matrix** -/
theorem same_iff (S S' : Merged n) : Same S S' ↔ mat S = mat S' := by
  refine ⟨fun h => ?_, fun h V U E F => ?_⟩
  · have := (told_apart _ _).mp (h [[]] [[]])
    simpa only [mat_through, mat_single, mat1_nil, Matrix.one_mul, Matrix.mul_one] using this
  · exact (told_apart _ _).mpr (by rw [mat_through, mat_through, h]) E F

theorem scores_form (E : Fam n) (S : Merged n) (F : Fam n) : (scores E S F : ℝ) = form (num F) (num E) (mat S) := scores_eq E S F

theorem oneShare_eq (L : ℕ) (hL : 1 ≤ L) (F : Fam n) (hF : num F ≠ 0) (S : Merged n) : oneShare L S F = stateOf F (effect L S) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have sz := size_pos hF
  have adj : (star (num F) ⬝ᵥ (mat S)ᴴ *ᵥ num F).re = (star (num F) ⬝ᵥ mat S *ᵥ num F).re := re_adjoint _ _
  rw [oneShare, scores_form, scores_form, form, form, mat_append, mat_append, mat_nothings, stateOf, effect]
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, add_re, real_smul, smul_eq_mul, re_ofReal_mul, adj]
  rw [show ((L : ℂ) * (star (num F) ⬝ᵥ num F)).re = L * (star (num F) ⬝ᵥ num F).re by rw [← ofReal_natCast, re_ofReal_mul]]
  field_simp; ring

/-! ## 2. The chain's K2 -/

/-- **the chain's K2,** clause by clause -/
structure Clauses2 (n : ℕ) : Prop where
  told : ∀ F F' : Fam n, (∀ (E : Fam n) (S : Merged n), scores E S F = scores E S F') ↔ ∀ i, count F i = count F' i
  number_tells : ∀ F F' : Fam n, num F = num F' ↔ ∀ i, count F i = count F' i
  number_adds : ∀ F F' : Fam n, num (F ++ F') = num F + num F'
  number_goes : ∀ (S : Merged n) (F : Fam n), num (after S F) = mat S *ᵥ num F
  scored : ∀ (E : Fam n) (S : Merged n) (F : Fam n), (scores E S F : ℝ) = form (num F) (num E) (mat S)
  one_form : ∀ β : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ,
    (∀ (E F : Fam n) (S : Merged n), β (num F) (num E) (mat S) = scores E S F) → ∀ x y M, β x y M = form x y M
  one_turn_unseen : ∀ F F' : Fam n, (∀ S : Merged n, scores F S F = scores F' S F') ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ num F' = u • num F
  numbers_near : ∀ (x : Fin n → ℂ) (d : ℝ), 0 < d → ∃ (F : Fam n) (L : ℕ), 1 ≤ L ∧ ∀ r, ‖num F r / L - x r‖ < d
  reached : ∀ x y : Reading n, ∃ u : Run n, run u x = y
  same_is : ∀ S S' : Merged n, Same S S' ↔ mat S = mat S'
  same_singly : ∀ S S' : Merged n, Same S S' ↔ ∀ e x : Reading n, scores [e] S [x] = scores [e] S' [x]
  same_by_counts : ∀ S S' : Merged n, Same S S' ↔ ∀ (F : Fam n) (i : Fin n × Bool), count (after S F) i = count (after S' F) i
  same_goes_on : ∀ S S' : Merged n, Same S S' → (∀ V U, Same (through V S U) (through V S' U)) ∧ ∀ R R', Same R R' → Same (S ++ R) (S' ++ R')
  every_matrix : (∀ A : Matrix (Fin n) (Fin n) ℂ, ∃ c : Run n →₀ ℝ, (c.sum fun u a => a • mat1 u) = A) ∧ ∀ c : Run n →₀ ℝ, (c.sum fun u a => a • mat1 u) = 0 ↔ c ∈ null n
  going_back : ∀ u : Run n, ∃ v : Run n, (∀ x, run v (run u x) = x ∧ run u (run v x) = x) ∧ mat1 v = (mat1 u)ᴴ
  share_is_settled : ∀ (L : ℕ) (S S' : Merged n), Same S S' → ∀ F F' : Fam n, (∀ i, count F i = count F' i) → oneShare L S F = oneShare L S' F' ∧ effect L S = effect L S'
  share_is : ∀ L : ℕ, 1 ≤ L → ∀ S : Merged n, (∀ F : Fam n, num F ≠ 0 → oneShare L S F = stateOf F (effect L S)) ∧
    ((∀ F : Fam n, num F ≠ 0 → 0 ≤ oneShare L S F ∧ oneShare L S F ≤ 1) ↔ (effect L S).PosSemidef ∧ (1 - effect L S).PosSemidef) ∧
    ((∃ S', Same S S' ∧ S'.length ≤ L) → (effect L S).PosSemidef ∧ (1 - effect L S).PosSemidef)
  /-- a share is a share of whole bills of trials: do each run, do the test, try every output. Each goes, and there is room for it and for what follows -/
  share_is_of_bills : ∀ S : Merged n, S ≠ [] → ∀ x : Reading n, oneShare S.length S [x] = (S.map fun u => ((marked (run (test x) (run u x))).card : ℝ)).sum / (S.length * (2 * n)) ∧
    ∀ u ∈ S, ∀ P : Page n, P.book = ∅ → P.reads = x → Goes (trial (u ++ test x)) P ∧ (left (trial (u ++ test x)) P).book = marked (run (test x) (run u x)) ∧ ∀ w, (left (trial (u ++ test x) ++ w) P).book.card ≤ 2 * n
  /-- lines leave every blank book blank exactly when none of them tries an output. And a run is had by such lines -/
  draws_nothing : (∀ w : List (Line n (Movers.many (n + 1))), (∀ P : Page n, P.book = ∅ → (left w P).book = ∅) ↔ ∀ ℓ ∈ w, ∃ s, ℓ = .hold s) ∧
    ∀ (u : Run n) (P : Page n), P.book = ∅ → Goes ((linesFor u).map .hold) P ∧ (left ((linesFor u).map .hold) P).reads = run u P.reads ∧ (left ((linesFor u).map .hold) P).book = ∅
  /-- two runs are scored alike, one reading tested by one, exactly when they leave one reading. And then whatever lines follow go after the one as after the other, and leave one reading and one book -/
  one_future : ∀ u v : Run n, ((∀ e x : Reading n, score e u x = score e v x) ↔ ∀ x, run u x = run v x) ∧
    ((∀ e x : Reading n, score e u x = score e v x) ↔ ∀ (w : List (Line n (Movers.many (n + 1)))) (P : Page n), P.book = ∅ →
      (Goes ((linesFor u).map .hold ++ w) P ↔ Goes ((linesFor v).map .hold ++ w) P) ∧ (left ((linesFor u).map .hold ++ w) P).reads = (left ((linesFor v).map .hold ++ w) P).reads ∧
        (left ((linesFor u).map .hold ++ w) P).book = (left ((linesFor v).map .hold ++ w) P).book)
  effects_span : ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun u : Run n => effect 1 [u])
  sure : (∀ L : ℕ, 1 ≤ L → effect L (List.replicate L []) = (1 : Matrix (Fin n) (Fin n) ℂ) ∧ ∀ F : Fam n, num F ≠ 0 → oneShare L (List.replicate L []) F = 1) ∧
    ∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ F : Fam n, num F ≠ 0 → stateOf F E = 1) → E = 1
  order : ∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ F : Fam n, num F ≠ 0 → 0 ≤ stateOf F E ∧ stateOf F E ≤ 1) → E.PosSemidef ∧ (1 - E).PosSemidef
  kept_apart : ∀ L : List (Fam n), L ≠ [] → (∀ F ∈ L, num F ≠ 0) → stateMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateMany L A) ∧ (densityMany L).PosSemidef ∧
    (densityMany L).trace = 1 ∧ ∀ X : Matrix (Fin n) (Fin n) ℂ, stateMany L X = (densityMany L * X).trace.re

theorem order_of (E : Matrix (Fin n) (Fin n) ℂ) (hE : Eᴴ = E) (h : ∀ F : Fam n, num F ≠ 0 → 0 ≤ stateOf F E ∧ stateOf F E ≤ 1) : E.PosSemidef ∧ (1 - E).PosSemidef := by
  refine ⟨form_tells E hE fun F => ?_, form_tells _ (by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hE]) fun F => ?_⟩
  · by_cases hF : num F = 0
    · simp [hF]
    · have := (h F hF).1; rw [stateOf] at this; exact (div_nonneg_iff.mp this).elim (fun a => a.1) fun a => absurd (size_pos hF) (_root_.not_lt.mpr a.2)
  · by_cases hF : num F = 0
    · simp [hF]
    · have := (h F hF).2; rw [stateOf, div_le_one (size_pos hF)] at this
      rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_re]; linarith

theorem effect_adj (L : ℕ) (S : Merged n) : (effect L S)ᴴ = effect L S := by
  rw [effect, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, conjTranspose_one, add_comm (mat S)ᴴ]; simp

/-- the formal sums of runs lose only what nothing tells from nought -/
theorem lost (c : Run n →₀ ℝ) (hc : (c.sum fun u a => a • mat1 u) = 0) : c ∈ null n := by
  classical
  choose s hs using every_doubled
  let q := (null n).mkQ
  have alike : ∀ S S' : Merged n, mat S = mat S' → q (formal S) = q (formal S') := fun S S' h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨S, S', (same_iff S S').mpr h, rfl⟩)
  have fapp : ∀ S S' : Merged n, formal (S ++ S') = formal S + formal S' := fun S S' => by simp [formal]
  let φ : Matrix (Fin n) (Fin n) GaussianInt →+ ((Run n →₀ ℝ) ⧸ null n) := AddMonoidHom.mk' (fun G => (1 / 2 : ℝ) • q (formal (s G))) fun G H => by
    rw [← smul_add, ← map_add, ← fapp]
    congr 1; refine alike _ _ ?_
    rw [mat_append, hs, hs, hs, Matrix.map_add _ (by simp), smul_add]
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ((Run n →₀ ℝ) ⧸ null n) := ∑ a, ∑ b,
    ((reLm.comp (Matrix.entryLinearMap ℝ ℂ a b)).smulRight (φ (single a b 1)) + (imLm.comp (Matrix.entryLinearMap ℝ ℂ a b)).smulRight (φ (single a b ⟨0, 1⟩)))
  have hΦ : ∀ G : Matrix (Fin n) (Fin n) GaussianInt, Φ (G.map GaussianInt.toComplex) = φ G := fun G => by
    conv_rhs => rw [matrix_eq_sum_single G]
    simp only [Φ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : single a b (G a b) = (G a b).re • single a b (1 : GaussianInt) + (G a b).im • single a b (⟨0, 1⟩ : GaussianInt) := by
      rw [smul_single, smul_single, ← single_add]; congr 1
      apply Zsqrtd.ext <;> simp
    rw [e, map_add, map_zsmul, map_zsmul]
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, Matrix.entryLinearMap_apply, map_apply, reLm_coe, imLm_coe, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  have run_is : ∀ u : Run n, q (Finsupp.single u 1) = Φ (mat1 u) := fun u => by
    obtain ⟨G, hG⟩ := mat_whole [u]
    rw [mat_single] at hG
    rw [← hG, hΦ]
    show _ = (1 / 2 : ℝ) • q (formal (s G))
    rw [alike (s G) [u, u] (by rw [hs, hG, mat_cons, mat_single, two_smul])]
    rw [show formal [u, u] = (2 : ℝ) • Finsupp.single u 1 by simp [formal, two_smul], map_smul, smul_smul]; norm_num
  have all : ∀ c : Run n →₀ ℝ, q c = Φ (c.sum fun u a => a • mat1 u) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [map_add, hf, hf', ← map_add, Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul])]
    | single u a =>
      rw [Finsupp.sum_single_index (by simp), map_smul, ← run_is, ← map_smul]; congr 1; simp
  have := all c
  rw [hc, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero _).mp this

theorem run_small (u : Run n) (v : Fin n → ℂ) : |(star v ⬝ᵥ mat1 u *ᵥ v).re| ≤ (star v ⬝ᵥ v).re := by
  have sq : ∀ w : Fin n → ℂ, 0 ≤ (star w ⬝ᵥ w).re := fun w => by rw [size_nonneg]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _
  have keep : star (mat1 u *ᵥ v) ⬝ᵥ mat1 u *ᵥ v = star v ⬝ᵥ v := by rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mat1_unitary, one_mulVec]
  have flip : (star (mat1 u *ᵥ v) ⬝ᵥ v).re = (star v ⬝ᵥ mat1 u *ᵥ v).re := by
    rw [star_mulVec, ← dotProduct_mulVec]; exact re_adjoint _ _
  have a := sq (v - mat1 u *ᵥ v); have b := sq (v + mat1 u *ᵥ v)
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, keep] at a
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, keep] at b
  simp only [sub_re, add_re, flip] at a b
  rw [abs_le]; constructor <;> linarith

theorem merged_small (S : Merged n) (v : Fin n → ℂ) : |(star v ⬝ᵥ mat S *ᵥ v).re| ≤ S.length * (star v ⬝ᵥ v).re := by
  induction S with
  | nil => simp [mat]
  | cons u S ih =>
    rw [mat_cons, add_mulVec, dotProduct_add, add_re, List.length_cons]; push_cast
    linarith [abs_add_le (star v ⬝ᵥ mat1 u *ᵥ v).re (star v ⬝ᵥ mat S *ᵥ v).re, run_small u v]

theorem effect_read (L : ℕ) (S : Merged n) (v : Fin n → ℂ) : (star v ⬝ᵥ effect L S *ᵥ v).re = (star v ⬝ᵥ v).re / 2 + (star v ⬝ᵥ mat S *ᵥ v).re / (2 * L) := by
  have adj : (star v ⬝ᵥ (mat S)ᴴ *ᵥ v).re = (star v ⬝ᵥ mat S *ᵥ v).re := re_adjoint _ _
  rw [effect]
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, add_re, real_smul, re_ofReal_mul, adj]
  rcases eq_or_ne (L : ℝ) 0 with h | h
  · simp [h]; ring
  · field_simp; ring

theorem clauses2 (n : ℕ) : Clauses2 n := by
  have same := same_iff (n := n)
  have eff : ∀ (L : ℕ) (S S' : Merged n), mat S = mat S' → effect L S = effect L S' := fun L S S' e => by rw [effect, effect, e]
  have bounds : ∀ (L : ℕ) (_ : 1 ≤ L) (S : Merged n), S.length ≤ L → (effect L S).PosSemidef ∧ (1 - effect L S).PosSemidef := fun L hL S hS => by
    refine order_of _ (effect_adj L S) fun F hF => ?_
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have sz := size_pos hF
    have b := merged_small S (num F)
    have b' : (S.length : ℝ) * (star (num F) ⬝ᵥ num F).re ≤ L * (star (num F) ⬝ᵥ num F).re := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) sz.le
    obtain ⟨b1, b2⟩ := abs_le.mp (b.trans b')
    rw [stateOf, effect_read, div_nonneg_iff, div_le_one sz]
    have e : (star (num F) ⬝ᵥ mat S *ᵥ num F).re / (2 * L) ≤ (star (num F) ⬝ᵥ num F).re / 2 ∧ -((star (num F) ⬝ᵥ num F).re / 2) ≤ (star (num F) ⬝ᵥ mat S *ᵥ num F).re / (2 * L) := by
      constructor
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
    exact ⟨Or.inl ⟨by linarith [e.2], sz.le⟩, by linarith [e.1]⟩
  refine
    { told := fun F F' => ?_
      number_tells := told_by_counts
      number_adds := num_append
      number_goes := num_after
      scored := scores_form
      one_form := fun β hβ => ?_
      one_turn_unseen := one_turn_unseen
      numbers_near := numbers_near
      reached := reached
      same_is := same
      same_singly := fun S S' => ?_
      same_by_counts := fun S S' => ?_
      same_goes_on := fun S S' e => ⟨fun V U => ?_, fun R R' e' => ?_⟩
      every_matrix := ⟨(runs n).every_matrix, fun c => ⟨lost c, fun hc => ?_⟩⟩
      going_back := (runs n).back
      share_is_settled := fun L S S' e F F' e' => ⟨?_, eff L S S' ((same S S').mp e)⟩
      share_is := fun L hL S => ⟨fun F hF => oneShare_eq L hL F hF S, ⟨fun hS => ?_, fun hS F hF => ?_⟩, ?_⟩
      share_is_of_bills := fun S hS x => ?_
      draws_nothing := ⟨draws_nothing_iff, fun u P h => ⟨goes_holds _ P h, linesFor_do u P h⟩⟩
      one_future := fun u v => ⟨one_future u v, (one_future u v).trans (alike_after u v)⟩
      effects_span := fun A hA => ?_
      sure := ⟨fun L hL => ⟨?_, fun F hF => ?_⟩, fun E hE hall => ?_⟩
      order := order_of
      kept_apart := fun L hL hF => ?_ }
  · rw [← told_by_counts]
    refine ⟨fun e => tests_tell _ _ fun E => ?_, fun e E S => ?_⟩
    · have := congrArg (Int.cast (R := ℝ)) (e E [[]]); rw [scores_form, scores_form, form, form, mat_single, mat1_nil, one_mulVec, one_mulVec] at this; linarith
    · have : (scores E S F : ℝ) = scores E S F' := by rw [scores_form, scores_form, e]
      exact_mod_cast this
  · -- one form and no other
    have spanM := span_runs n
    let fM : (x y : Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ := fun x y =>
      { toFun := form x y
        map_add' := fun A B => by simp only [form, add_mulVec, dotProduct_add, add_re]; ring
        map_smul' := fun c A => by simp only [form, smul_mulVec, dotProduct_smul, real_smul, re_ofReal_mul, RingHom.id_apply, smul_eq_mul]; ring }
    have s1 : ∀ E F, β (num F) (num E) = fM (num F) (num E) := fun E F => LinearMap.ext_on spanM (by
      rintro _ ⟨u, rfl⟩; have := hβ E F [u]; rw [scores_form, mat_single] at this; exact this)
    let fY : (x : Fin n → ℂ) → (M : Matrix (Fin n) (Fin n) ℂ) → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun x M =>
      { toFun := fun y => form x y M
        map_add' := fun a b => by simp only [form, star_add, add_dotProduct, add_re]; ring
        map_smul' := fun c a => by simp only [form, star_smul, star_trivial, smul_dotProduct, real_smul, re_ofReal_mul, RingHom.id_apply, smul_eq_mul]; ring }
    have s2 : ∀ F y M, β (num F) y M = form (num F) y M := fun F y M => by
      have : (LinearMap.applyₗ M : (Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) ∘ₗ β (num F) = fY (num F) M := LinearMap.ext_on (span_numbers n) (by
        rintro _ ⟨E, rfl⟩; exact LinearMap.congr_fun (s1 E F) M)
      exact LinearMap.congr_fun this y
    let fX : (y : Fin n → ℂ) → (M : Matrix (Fin n) (Fin n) ℂ) → (Fin n → ℂ) →ₗ[ℝ] ℝ := fun y M =>
      { toFun := fun x => form x y M
        map_add' := fun a b => by simp only [form, mulVec_add, dotProduct_add, add_re]; ring
        map_smul' := fun c a => by simp only [form, mulVec_smul, dotProduct_smul, real_smul, re_ofReal_mul, RingHom.id_apply, smul_eq_mul]; ring }
    intro x y M
    have : (LinearMap.applyₗ M : (Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.applyₗ y : ((Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) →ₗ[ℝ] _) ∘ₗ β = fX y M :=
      LinearMap.ext_on (span_numbers n) (by rintro _ ⟨F, rfl⟩; exact s2 F y M)
    exact LinearMap.congr_fun this x
  · rw [same]
    refine ⟨fun e e' x => (told_apart S S').mpr e _ _, fun e => tell _ _ fun e' x => ?_⟩
    have := congrArg (Int.cast (R := ℝ)) (e e' x); rw [scores_eq, scores_eq, num_one, num_one] at this; linarith
  · rw [same]
    simp only [← told_by_counts, num_after]
    refine ⟨fun e F => by rw [e], fun e => mat_ext_vec _ _ fun x => by have := e [x]; rwa [num_one] at this⟩
  · rw [same, mat_through, mat_through, (same S S').mp e]
  · rw [same, mat_append, mat_append, (same S S').mp e, (same R R').mp e']
  · refine Submodule.span_induction (p := fun c _ => (c.sum fun u a => a • mat1 u) = 0) ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_) hc
    · have f : ∀ S : Merged n, ((formal S).sum fun u a => a • mat1 u) = mat S := fun S => by
        induction S with
        | nil => simp [formal, mat]
        | cons u S ih =>
          rw [show formal (u :: S) = Finsupp.single u 1 + formal S by simp [formal], Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), ih, Finsupp.sum_single_index (by simp), mat_cons, one_smul]
      rintro _ ⟨S, S', e, rfl⟩
      rw [Finsupp.sum_sub_index (by intros; rw [sub_smul]), f, f, (same S S').mp e, sub_self]
    · rw [Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), ha, hb, add_zero]
    · rw [Finsupp.sum_smul_index' (by simp)]; simp only [smul_assoc]; rw [← Finsupp.smul_sum, ha, smul_zero]
  · have e1 := (same S S').mp e; have e2 := (told_by_counts F F').mpr e'
    simp only [oneShare, scores_form, form, mat_append, e1, e2]
  · exact order_of _ (effect_adj L S) fun F hF => by rw [← oneShare_eq L hL F hF S]; exact hS F hF
  · rw [oneShare_eq L hL F hF S, stateOf]
    have a := (Complex.le_def.mp (hS.1.dotProduct_mulVec_nonneg (num F))).1; have b := (Complex.le_def.mp (hS.2.dotProduct_mulVec_nonneg (num F))).1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_re] at b
    simp only [zero_re] at a b
    exact ⟨div_nonneg a (size_pos hF).le, (div_le_one (size_pos hF)).mpr (by linarith)⟩
  · rintro ⟨S', e, hS'⟩; rw [eff L S S' ((same S S').mp e)]; exact bounds L hL S' hS'
  · -- a share of whole bills
    refine ⟨by rw [share_of_bills]; congr 2; refine List.map_congr_left fun u _ => ?_; rw [marked_after_test, alikeAt_card], fun u _ P hP hx => ?_⟩
    obtain ⟨a, b, -⟩ := trial_does (u ++ test x) P hP
    exact ⟨a, by rw [b, run_append, hx], fun w => there_is_room _ P⟩
  · -- effects of single runs span what is its own adjoint
    obtain ⟨c, hc⟩ := (runs n).every_matrix A
    set V := Submodule.span ℝ (Set.range fun u : Run n => effect 1 [u]) with hV
    have e1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ V := by
      have : effect 1 [[]] = (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [effect, mat_single, mat1_nil, conjTranspose_one, ← two_smul ℝ (1 : Matrix (Fin n) (Fin n) ℂ), smul_smul, ← add_smul]; norm_num
      rw [← this]; exact Submodule.subset_span ⟨[], rfl⟩
    have e2 : ∀ u : Run n, (1 / 2 : ℝ) • (mat1 u + (mat1 u)ᴴ) ∈ V := fun u => by
      have : (1 / 2 : ℝ) • (mat1 u + (mat1 u)ᴴ) = (2 : ℝ) • effect 1 [u] - 1 := by
        rw [effect, mat_single]; push_cast; module
      rw [this]; exact V.sub_mem (V.smul_mem _ (Submodule.subset_span ⟨u, rfl⟩)) e1
    have e3 : A = c.sum fun u a => a • ((1 / 2 : ℝ) • (mat1 u + (mat1 u)ᴴ)) := by
      have : A = (1 / 2 : ℝ) • (A + Aᴴ) := by rw [hA, ← two_smul ℝ A, smul_smul]; norm_num
      rw [this]; conv_lhs => rw [← hc]
      rw [Finsupp.sum, Finsupp.sum, conjTranspose_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [conjTranspose_smul, star_trivial, ← smul_add, smul_comm]
    rw [e3]; exact V.sum_mem fun u _ => V.smul_mem _ (e2 u)
  · have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    rw [effect, mat_nothings, conjTranspose_smul, conjTranspose_one, star_natCast, ← two_smul ℝ ((L : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)), show ((L : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = (L : ℝ) • 1 by ext; simp,
      smul_smul, smul_smul, ← add_smul, show (1 / 2 + 1 / (4 * (L : ℝ)) * 2 * L : ℝ) = 1 by field_simp; norm_num, one_smul]
  · rw [oneShare, div_self]
    rw [scores_form, form, mat_append, mat_nothings, ← add_smul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, show ((L : ℂ) + L) = ((L + L : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    have := size_pos hF; have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  · have a := order_of E hE fun F hF => by rw [hall F hF]; norm_num
    have b := order_of ((2 : ℝ) • 1 - E) (by rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hE]; simp) fun F hF => by
      have e1 : stateOf F (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by rw [stateOf, one_mulVec, div_self (size_pos hF).ne']
      have : stateOf F ((2 : ℝ) • 1 - E) = 1 := by
        show stateMap F _ = 1; rw [map_sub, map_smul]; show 2 • stateOf F 1 - stateOf F E = 1; rw [e1, hall F hF]; norm_num
      rw [this]; norm_num
    have b2 : (E - 1).PosSemidef := by have := b.2; rwa [show (1 : Matrix (Fin n) (Fin n) ℂ) - ((2 : ℝ) • 1 - E) = E - 1 by rw [two_smul]; abel] at this
    have t1 : (E - 1).trace = 0 := le_antisymm (by have := a.2.trace_nonneg; rw [← neg_sub, trace_neg, neg_nonneg] at this; exact this) b2.trace_nonneg
    exact sub_eq_zero.mp (b2.trace_eq_zero_iff.mp t1)
  · obtain ⟨a, b⟩ := many_is L hL hF
    refine ⟨by rw [many_trace L hF, Matrix.mul_one, b]; rfl, fun A hA => ?_, a, b, many_trace L hF⟩
    rw [many_trace L hF]
    obtain ⟨X, hX⟩ := root A hA
    rw [← hX, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact (Complex.le_def.mp (a.mul_mul_conjTranspose_same X).trace_nonneg).1

end Minimal.Stages
#print axioms Minimal.Stages.clauses2
