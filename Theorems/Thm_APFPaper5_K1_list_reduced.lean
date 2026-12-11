/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_list_reduced
title: Reductions among the sentences used beyond the eight on the count route: the other reading of a distinction is a two-sided physical fact; every combination of sides from closure under turning one over; numbers of a pair are functions of counts; an additive number is linear in the counts; a step that keeps overlaps erases nothing, commutes with the opposite and returns
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 18:56 HST ("These are almost all derivable"), on the list of
 fourteen sentences given at 18:53 HST. FOUNDATION_INPUTS B02 in declared form.
 Thm_APFPaper5_K1_hold_turns_one_over. Thm_APFPaper5_K1_two_marks_minimum.
consumes_inputs: B02 (APFB02.B02SourceMeaning) as a hypothesis in the first theorem. None in the others.
statement: (APFB02.other_reading_is_two_sided_fact) under B02 a distinction read the other way is constant on
 each physical object and takes both values.
 (all_patterns_of_closed_under_turning_over, allSidesHeld_of_turning_over) if some potential state exists and
 for every potential state and every distinction there is a potential state that differs on that distinction
 alone, then every combination of sides is held by some potential state.
 (pair_number_is_function_of_oppositions) a number attached to a pair of records that is unchanged by
 rearranging and by reading the other way is the same for two pairs opposed on equally many distinctions.
 (additive_count_number_is_linear) a number depending on two counts that adds over separate families is a
 fixed amount for each unit of the one count plus a fixed amount for each unit of the other.
 (eq_of_overlap_eq_card, eq_opposite_of_overlap_eq_neg_card) two records with the largest overlap are the
 same; with the least, opposite. (step_injective_of_keeps_overlaps, step_commutes_with_opposite,
 step_returns_of_keeps_overlaps) a step that keeps the overlap of every two records sends different records
 to different records, sends opposites to opposites, and with finitely many distinctions returns, a step
 being undone by repeating.
reading: on the count route the fourteen sentences reduce to fewer. See NOTE_derivation_pass_35.
not_claimed: that the other reading of a distinction is served by the same protocols at the same cost
 (supplied); that any step is admitted; that a step keeping overlaps is a rearrangement of marks (the standard
 converse, not typed).
-/
import Definitions.Def_APF_B02_DeclaredInput
import Theorems.Thm_APFPaper5_K1_hold_turns_one_over
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

theorem APFB02.other_reading_is_two_sided_fact {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (hB02 : APFB02.B02SourceMeaning Cont Delta maintained sufficient usesToRealize)
    (g : Context) (d : {f : X g → Bool // Delta g f}) :
    (∀ x y : X g, Cont g x = Cont g y → (!(d.val x)) = !(d.val y)) ∧
      ∃ x y : X g, (!(d.val x)) ≠ !(d.val y) := by
  obtain ⟨h1, ⟨x, y, hxy⟩, _⟩ := hB02 g d
  have hb : ∀ a b : Bool, (!a) = (!b) → a = b := by decide
  exact ⟨fun x y h => by rw [h1 x y h], x, y, fun e => hxy (hb _ _ e)⟩

namespace APFPaper5.K1

theorem bool_ne_not (x y : Bool) (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp at h ⊢

theorem all_patterns_of_closed_under_turning_over {D : Type*} [Fintype D] [DecidableEq D]
    (P : Set (D → Bool)) (hne : P.Nonempty)
    (hclosed : ∀ v ∈ P, ∀ d : D, Function.update v d (!(v d)) ∈ P) (w : D → Bool) : w ∈ P := by
  have key : ∀ S : Finset D, ∀ v ∈ P, ∀ u : D → Bool, (∀ d, d ∉ S → u d = v d) → u ∈ P := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro v hv u hu
      have e : u = v := funext (fun d => hu d (by simp))
      rw [e]
      exact hv
    | insert a S ha ih =>
      intro v hv u hu
      by_cases hua : u a = v a
      · refine ih v hv u (fun d hd => ?_)
        by_cases hda : d = a
        · rw [hda]
          exact hua
        · exact hu d (fun hmem => by
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hda h
            · exact hd h)
      · refine ih (Function.update v a (!(v a))) (hclosed v hv a) u (fun d hd => ?_)
        by_cases hda : d = a
        · rw [hda, Function.update_self]
          exact bool_ne_not _ _ hua
        · rw [Function.update_of_ne hda]
          exact hu d (fun hmem => by
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hda h
            · exact hd h)
  obtain ⟨v, hv⟩ := hne
  exact key Finset.univ v hv w (fun d hd => absurd (Finset.mem_univ d) hd)

theorem allSidesHeld_of_turning_over {X D : Type*} [Fintype D] [DecidableEq D] [Nonempty X]
    (reads : D → X → Bool)
    (hturn : ∀ (x : X) (d : D), ∃ y : X, reads d y = !(reads d x) ∧
      ∀ e : D, e ≠ d → reads e y = reads e x) : AllSidesHeld reads := by
  intro w
  have h := all_patterns_of_closed_under_turning_over
    {v : D → Bool | ∃ x : X, ∀ d : D, reads d x = v d}
    (by
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨fun d => reads d x, x, fun _ => rfl⟩)
    (by
      rintro v ⟨x, hx⟩ d
      obtain ⟨y, hy1, hy2⟩ := hturn x d
      refine ⟨y, fun e => ?_⟩
      by_cases hed : e = d
      · rw [hed, Function.update_self, hy1, hx d]
      · rw [Function.update_of_ne hed, hy2 e hed, hx e]) w
  exact h

theorem pair_number_is_function_of_oppositions {D A : Type*} [Fintype D] [DecidableEq D]
    (F : (D → Bool) → (D → Bool) → A)
    (hF : ∀ (f : D → Bool) (sigma : D ≃ D) (v w : D → Bool),
      F (rename f (rearrange sigma v)) (rename f (rearrange sigma w)) = F v w)
    (v w v' w' : D → Bool)
    (h : Fintype.card {d : D // v' d ≠ w' d} = Fintype.card {d : D // v d ≠ w d}) :
    F v' w' = F v w := by
  obtain ⟨sigma, f, e1, e2⟩ := pairs_alike_of_equal_oppositions v w v' w' h
  rw [← e1, ← e2]
  exact hF f sigma v w

theorem additive_count_number_is_linear (h : ℕ → ℕ → ℝ)
    (hadd : ∀ a k a' k' : ℕ, h (a + a') (k + k') = h a k + h a' k') (a k : ℕ) :
    h a k = (a : ℝ) * h 1 0 + (k : ℝ) * h 0 1 := by
  have h00 : h 0 0 = 0 := by
    have e := hadd 0 0 0 0
    simp only [Nat.add_zero] at e
    linarith
  have ha : ∀ n : ℕ, h n 0 = (n : ℝ) * h 1 0 := by
    intro n
    induction n with
    | zero => rw [h00, Nat.cast_zero, zero_mul]
    | succ m ih =>
      have e := hadd m 0 1 0
      simp only [Nat.add_zero] at e
      rw [e, ih, Nat.cast_succ]
      ring
  have hk : ∀ n : ℕ, h 0 n = (n : ℝ) * h 0 1 := by
    intro n
    induction n with
    | zero => rw [h00, Nat.cast_zero, zero_mul]
    | succ m ih =>
      have e := hadd 0 m 0 1
      simp only [Nat.add_zero] at e
      rw [e, ih, Nat.cast_succ]
      ring
  have e := hadd a 0 0 k
  simp only [Nat.add_zero, Nat.zero_add] at e
  rw [e, ha, hk]

theorem eq_of_overlap_eq_card {D : Type*} [Fintype D] (v w : D → Bool)
    (h : overlapOn Finset.univ v w = ((Finset.univ : Finset D).card : ℝ)) : v = w := by
  have h2 := overlap_eq_agree_sub_oppose Finset.univ v w
  have h3 := agree_add_oppose Finset.univ v w
  have h0 : opposeOn Finset.univ v w = 0 := by linarith
  unfold opposeOn at h0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => by
    by_cases hd : v d = w d
    · rw [if_pos hd]
    · rw [if_neg hd]
      exact zero_le_one)).mp h0
  funext d
  by_contra hd
  have e := hz d (Finset.mem_univ d)
  rw [if_neg hd] at e
  exact one_ne_zero e

theorem opposite_opposite {D : Type*} (v : D → Bool) : opposite (opposite v) = v := by
  funext d
  unfold opposite
  rw [Bool.not_not]

theorem eq_opposite_of_overlap_eq_neg_card {D : Type*} [Fintype D] (v w : D → Bool)
    (h : overlapOn Finset.univ v w = - ((Finset.univ : Finset D).card : ℝ)) : w = opposite v := by
  have h1 : overlapOn Finset.univ v (opposite w) = ((Finset.univ : Finset D).card : ℝ) := by
    rw [overlap_opposite_right, h, neg_neg]
  have e := eq_of_overlap_eq_card v (opposite w) h1
  rw [e, opposite_opposite]

theorem step_injective_of_keeps_overlaps {D : Type*} [Fintype D] (g : (D → Bool) → D → Bool)
    (hiso : ∀ x y : D → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y) :
    Function.Injective g := by
  intro x y hxy
  have h := hiso x y
  rw [hxy, overlap_of_same_alignment] at h
  exact eq_of_overlap_eq_card x y h.symm

theorem step_commutes_with_opposite {D : Type*} [Fintype D] (g : (D → Bool) → D → Bool)
    (hiso : ∀ x y : D → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y) (x : D → Bool) :
    g (opposite x) = opposite (g x) := by
  apply eq_opposite_of_overlap_eq_neg_card
  rw [hiso, overlap_opposite_right, overlap_of_same_alignment]

theorem step_returns_of_keeps_overlaps {D : Type*} [Fintype D] (g : (D → Bool) → D → Bool)
    (hiso : ∀ x y : D → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y) (v : D → Bool) :
    ∃ n : ℕ, 0 < n ∧ g^[n] v = v ∧ g^[n - 1] (g v) = v := by
  obtain ⟨k, n, hn, h⟩ := APFPaper5.K3.every_state_comes_to_return g v
  have e : g^[k] (g^[n] v) = g^[k] v := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact h
  have hv : g^[n] v = v := (step_injective_of_keeps_overlaps g hiso).iterate k e
  exact ⟨n, hn, hv, APFPaper5.K3.undo_is_a_repeat g v n hn hv⟩

end APFPaper5.K1
