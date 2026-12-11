/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-06; not gated, not reviewed)
name: BF_under_call_38_BFs_equalities_on_each_places_two_outputs_are_the_primary_algebras_on_two_variables_its_Theorems_4_2_and_4_3_follow_and_the_knock_adds_only_order_in_time
title: Under call 38, BF's equalities on each place's two outputs are the primary algebra's on two variables; its
 Theorems 4.2 and 4.3 follow, and the knock adds only order in time
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Kauffman and Collings 2019 (arXiv 1905.12891v2), Section 4. Record 127, call 43: BF is
 the arithmetic of holds, typed in Lean with its completeness, no input change. The builder's MSG 133 (16:25)
 assigns it to Sib, typed her way: BF's equalities on a place's two outputs as the primary algebra's on two
 variables, under call 38, via row 463; the knock as the renaming (F1, F2) to (cross F2, F1); BF's Theorems 4.2 and
 4.3 as consequences. Uses row 462 (LawsOfForm.algebraic_completeness) and row 463 (Sib's bridge).
status: PROVED, at this seat.
statement: in words.
 1. Theorem 4.2, in values: every BF expression reads, at every valuation, as its pair of primary expressions.
 2. Every choice of simple values for the BF variables comes from a valuation of the primary variables.
 3. Theorem 4.3, both ways: two BF expressions are demonstrably equal exactly when they are arithmetically equal.
 4. SQRT is the knock on values and the renaming (F1, F2) to (cross F2, F1) on pairs. Two square roots are BF's
    mark, crossing both parts. Four are demonstrably nothing. One is not: a single step is seen.
 5. Under call 38, with place n's two outputs read as distinctions 2n and 2n + 1: every combination of sides held
    (B02's second sentence, as typed) if and only if, for all BF expressions F and G, F and G are demonstrably equal
    exactly when they read alike at every state.
note: So BF is cited, not added to Layer 0: its equalities are the primary algebra's on the two parts, and its
 completeness is the primary algebra's (row 462) applied to each part. What the knock adds beyond a renaming is
 order in time: a run of knocks is counted in steps, and BF's equalities see the count only up to four (item 4).
 Nothing here derives a hold, a step, or that a place has two outputs; call 38 supplies the reading of an output
 as a distinction. Not B02's first sentence. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_BF_the_BF_calculus_of_Kauffman_and_Collings_its_expressions_the_pair_of_primary_expressions_each_reduces_to_and_its_values_as_pairs
import Theorems.Thm_APFB02_under_call_38_every_combination_of_sides_held_is_exactly_what_makes_the_primary_algebra_decide_every_equality_of_readings_at_the_states_Sibs_bridge

set_option autoImplicit false

open LawsOfForm APFPaper5.K2.RunOfKnocks

namespace BF

/-- 1. Theorem 4.2, in values: an expression reads as its pair of primary expressions. -/
theorem bfVal_pairs (ρ : Nat → Bool) : ∀ F : BFExpr,
    bfVal (pairs ρ) F = (eval ρ (pairOf F).1, eval ρ (pairOf F).2)
  | .blank => rfl
  | .var _ => rfl
  | .juxt a b => by simp only [bfVal, pairOf, eval, bfVal_pairs ρ a, bfVal_pairs ρ b]
  | .sqrt a => by simp only [bfVal, pairOf, eval, bfVal_pairs ρ a, knock]

/-- 2. Every choice of simple values for the BF variables comes from a valuation of the primary variables. -/
theorem every_pair_valuation_is_pairs (τ : Nat → Bool × Bool) : ∃ ρ : Nat → Bool, pairs ρ = τ := by
  refine ⟨fun x => if x % 2 = 0 then (τ (x / 2)).1 else (τ (x / 2)).2, ?_⟩
  funext n
  have h1 : 2 * n % 2 = 0 := by omega
  have h3 : 2 * n / 2 = n := by omega
  have h4 : (2 * n + 1) / 2 = n := by omega
  simp [pairs, h1, h3, h4]

/-- 3. Theorem 4.3, both ways: demonstrable equality is arithmetical equality. -/
theorem demonstrable_iff_arithEquiv (F G : BFExpr) : Demonstrable F G ↔ ArithEquiv F G := by
  unfold Demonstrable ArithEquiv
  rw [algebraic_completeness, algebraic_completeness]
  constructor
  · rintro ⟨h1, h2⟩ τ
    obtain ⟨ρ, rfl⟩ := every_pair_valuation_is_pairs τ
    rw [bfVal_pairs, bfVal_pairs, h1 ρ, h2 ρ]
  · intro h
    refine ⟨fun ρ => ?_, fun ρ => ?_⟩
    · have e := h (pairs ρ)
      rw [bfVal_pairs, bfVal_pairs, Prod.mk.injEq] at e
      exact e.1
    · have e := h (pairs ρ)
      rw [bfVal_pairs, bfVal_pairs, Prod.mk.injEq] at e
      exact e.2

/-- BF's Theorem 4.3 as its authors state it: an arithmetical equivalence is demonstrable. -/
theorem axiomatic_completeness {F G : BFExpr} (h : ArithEquiv F G) : Demonstrable F G :=
  (demonstrable_iff_arithEquiv F G).2 h

/-- 4a. SQRT acts on values by the knock. -/
theorem bfVal_sqrt (τ : Nat → Bool × Bool) (F : BFExpr) : bfVal τ (.sqrt F) = knock (bfVal τ F) := rfl

/-- 4b. SQRT is the renaming (F1, F2) to (cross F2, F1). -/
theorem pairOf_sqrt (F : BFExpr) : pairOf (.sqrt F) = (.cross (pairOf F).2, (pairOf F).1) := rfl

/-- 4c. Two square roots are BF's mark: both parts crossed. -/
theorem pairOf_sqrt_sqrt (F : BFExpr) :
    pairOf (.sqrt (.sqrt F)) = (.cross (pairOf F).1, .cross (pairOf F).2) := rfl

/-- 4d. Four square roots are demonstrably nothing. -/
theorem sqrt_four (F : BFExpr) : Demonstrable (.sqrt (.sqrt (.sqrt (.sqrt F)))) F := by
  apply axiomatic_completeness
  intro τ
  simp only [bfVal_sqrt]
  rcases bfVal τ F with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- 4e. One square root is not demonstrably nothing: a single step is seen. -/
theorem sqrt_once_is_seen : ¬ Demonstrable (.sqrt .blank) .blank := by
  rw [demonstrable_iff_arithEquiv]
  intro h
  have e := h (fun _ => (false, false))
  simp [bfVal, knock] at e

/-- The first part of `emb a` reads as `a`. -/
theorem emb_fst (ρ : Nat → Bool) : ∀ a : Expr, eval ρ (pairOf (emb a)).1 = eval ρ a
  | .blank => rfl
  | .var x => by
      by_cases hx : x % 2 = 0
      · have e : 2 * (x / 2) = x := by omega
        simp [emb, hx, pairOf, eval, e]
      · have e : 2 * (x / 2) + 1 = x := by omega
        simp [emb, hx, pairOf, eval, e]
  | .cross a => by simp only [emb, pairOf, eval, emb_fst ρ a]
  | .beside a b => by simp only [emb, pairOf, eval, emb_fst ρ a, emb_fst ρ b]

/-- 5. Under call 38: B02's second sentence, as typed, holds exactly when BF decides every equality of holds'
readings at the states, place n reading distinctions 2n and 2n + 1. -/
theorem every_combination_held_iff_BF_decides_the_readings {S : Type} (side : Nat → S → Bool) :
    APFB02.EveryCombinationHeld side ↔
    ∀ F G : BFExpr, Demonstrable F G ↔
      ∀ s : S, bfVal (atState side s) F = bfVal (atState side s) G := by
  rw [APFB02.UnderCall38.every_combination_held_iff_the_algebra_decides_the_readings]
  constructor
  · intro H F G
    unfold Demonstrable
    simp only [atState, bfVal_pairs, Prod.mk.injEq]
    rw [H, H]
    constructor
    · rintro ⟨h1, h2⟩ s
      exact ⟨h1 s, h2 s⟩
    · intro h
      exact ⟨fun s => (h s).1, fun s => (h s).2⟩
  · intro H a b
    constructor
    · intro hab s
      exact (algebraic_completeness a b).1 hab _
    · intro hs
      have hd := (H (.juxt (emb a) topSecond) (.juxt (emb b) topSecond)).2 (by
        intro s
        simp only [atState, bfVal_pairs, pairOf, topSecond, eval, emb_fst, hs s]
        simp)
      have hv := (algebraic_completeness _ _).1 hd.1
      rw [algebraic_completeness]
      intro ρ
      have e := hv ρ
      simp only [pairOf, topSecond, eval, emb_fst] at e
      simpa using e

end BF
