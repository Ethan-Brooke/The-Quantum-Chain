/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_every_side_pattern
title: "Every combination of sides is held by some potential state": what it gives, that it holds when potential states are the alignments, and that B02's declared form alone does not give it
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 18:19 HST. Def_APFPaper5_K1_RegionSymmetries.
 Thm_APFPaper5_K1_alignment_count. FOUNDATION_INPUTS B02 in declared form.
consumes_inputs: none as hypotheses. In the last theorem B02's declared form is PROVED of supplied data,
 which certifies nothing about the physical input.
statement: (allSidesHeld_of_alignments) when the potential states of a family are its alignments, every
 combination of sides is held by one. (both_sides_of_allSidesHeld) the statement gives, for each distinction,
 a potential state on each side, which is the clause B02 declares. (every_number_of_oppositions_occurs) for
 an alignment v of a family S and any part T of S there is an alignment opposed to v exactly on T; its overlap
 with v is the size of S less twice the size of T. (every_relation_between_potential_states) under the
 statement, for every part T of a finite family two potential states are opposed exactly as many times as T
 has members: the relation skips no value. (APFB02.form_allows_tied_distinctions) supplied data on three raw
 states meet B02's declared form with two distinctions, neither the other read the other way, for which one
 combination of sides is held by no raw state.
reading: the author's statement is about potential states. It is stronger than B02's clause and consistent
 with it. It holds by construction when a potential state is read as an alignment of the region's
 distinctions.
not_claimed: that the statement follows from the declared forms (the last theorem shows B02's form alone does
 not give it; no supplied world meeting all eight with a tied pair was built in this pass); which potential
 states are actual or admissible; anything continuous; the rate.
-/
import Definitions.Def_APFPaper5_K1_RegionSymmetries
import Definitions.Def_APF_B02_DeclaredInput
import Theorems.Thm_APFPaper5_K1_alignment_count
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace APFPaper5.K1

theorem allSidesHeld_of_alignments (D : Type*) :
    AllSidesHeld (fun (d : D) (x : D → Bool) => x d) := fun v => ⟨v, fun _ => rfl⟩

theorem both_sides_of_allSidesHeld {X D : Type*} (reads : D → X → Bool) (h : AllSidesHeld reads)
    (d : D) : (∃ x : X, reads d x = true) ∧ ∃ y : X, reads d y = false := by
  obtain ⟨x, hx⟩ := h (fun _ => true)
  obtain ⟨y, hy⟩ := h (fun _ => false)
  exact ⟨⟨x, hx d⟩, ⟨y, hy d⟩⟩

theorem every_number_of_oppositions_occurs {D : Type*} [DecidableEq D] (S T : Finset D)
    (hT : T ⊆ S) (v : D → Bool) :
    ∃ w : D → Bool, opposeOn S v w = (T.card : ℝ) ∧
      overlapOn S v w = (S.card : ℝ) - 2 * (T.card : ℝ) := by
  have key : opposeOn S v (fun d => if d ∈ T then !(v d) else v d) = (T.card : ℝ) := by
    unfold opposeOn
    have h1 : ∀ d : D, (if v d = (if d ∈ T then !(v d) else v d) then (0 : ℝ) else 1)
        = if d ∈ T then 1 else 0 := by
      intro d
      by_cases hd : d ∈ T
      · rw [if_pos hd, if_pos hd]
        cases v d <;> simp
      · rw [if_neg hd, if_neg hd, if_pos rfl]
    rw [Finset.sum_congr rfl (fun d _ => h1 d)]
    rw [← Finset.sum_subset hT (fun x _ hx => if_neg hx)]
    rw [Finset.sum_congr rfl (fun d hd => if_pos hd), Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨fun d => if d ∈ T then !(v d) else v d, key, ?_⟩
  have h2 := overlap_eq_agree_sub_oppose S v (fun d => if d ∈ T then !(v d) else v d)
  have h3 := agree_add_oppose S v (fun d => if d ∈ T then !(v d) else v d)
  linarith

theorem every_relation_between_potential_states {X D : Type*} [Fintype D] [DecidableEq D]
    (reads : D → X → Bool) (h : AllSidesHeld reads) (T : Finset D) :
    ∃ x y : X,
      opposeOn Finset.univ (fun d => reads d x) (fun d => reads d y) = (T.card : ℝ) ∧
      overlapOn Finset.univ (fun d => reads d x) (fun d => reads d y)
        = ((Finset.univ : Finset D).card : ℝ) - 2 * (T.card : ℝ) := by
  obtain ⟨x, hx⟩ := h (fun _ => true)
  obtain ⟨w, hw1, hw2⟩ := every_number_of_oppositions_occurs Finset.univ T (Finset.subset_univ T)
    (fun _ : D => true)
  obtain ⟨y, hy⟩ := h w
  have ex : (fun d => reads d x) = fun _ : D => true := funext hx
  have ey : (fun d => reads d y) = w := funext hy
  exact ⟨x, y, by rw [ex, ey]; exact hw1, by rw [ex, ey]; exact hw2⟩

end APFPaper5.K1

theorem APFB02.form_allows_tied_distinctions :
    ∃ (Delta : Unit → (Fin 3 → Bool) → Prop) (d1 d2 : Fin 3 → Bool),
      APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => Fin 3)
        (P := fun _ => Unit) (Record := fun _ => Unit)
        (fun _ x q => q = x) Delta (fun _ _ _ => True) (fun _ _ _ _ => True)
        (fun _ _ _ _ => True) ∧
      Delta () d1 ∧ Delta () d2 ∧ (∃ x, d1 x = d2 x) ∧ (∃ x, d1 x ≠ d2 x) ∧
      ¬ ∃ x, d1 x = false ∧ d2 x = true := by
  refine ⟨fun _ d => d = (fun i => decide (1 ≤ i.val)) ∨ d = (fun i => decide (2 ≤ i.val)),
    fun i => decide (1 ≤ i.val), fun i => decide (2 ≤ i.val), ?_, Or.inl rfl, Or.inr rfl,
    ⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  · intro g d
    cases g
    refine ⟨fun x y h => ?_, ?_, (), fun _ => True, fun _ _ => trivial, trivial, trivial⟩
    · have e : (x = x) = (x = y) := congrFun h x
      have hxy : x = y := cast e rfl
      rw [hxy]
    · rcases d.2 with h | h
      · exact ⟨(0 : Fin 3), (2 : Fin 3), by rw [h]; decide⟩
      · exact ⟨(0 : Fin 3), (2 : Fin 3), by rw [h]; decide⟩
  · rintro ⟨x, h1, h2⟩
    have a := of_decide_eq_false h1
    have b := of_decide_eq_true h2
    omega
