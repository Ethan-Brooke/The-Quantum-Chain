/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFB02_under_call_38_every_combination_of_sides_held_is_exactly_what_makes_the_primary_algebra_decide_every_equality_of_readings_at_the_states_Sibs_bridge
title: Under call 38, every combination of sides held is exactly what makes the primary algebra decide every
 equality of readings at the states. Sib's bridge from B02 to the basement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's PROPOSAL of 2026-12-06 15:26 and its file Sol_sides_held_iff_complete.lean (sha256
 e96c4293…6fc71), proof and helper lemmas unchanged. The author to this seat, 16:15 Pacific: "See note from CB I
 approve as directed" (record 127): call 38, yes. Call 38: a distinction of a context is read as a variable of the
 primary algebra; its value at a potential state is the side of the distinction that state lies on. B02's second
 sentence as typed: APFB02.EveryCombinationHeld (Def_APFB02_EachTakesBothSides), at inputs revision 2026-11-14.1
 and carried since.
status: PROVED. Sib wrote the proof; built here unconditionally against the archive's completeness, carried in by
 this pass. Distinctions are indexed by the algebra's variables (Nat), which is call 38.
statement: in words.
 1. For any set of potential states and any reading of a side for each distinction: every combination of sides of
    every finite family is held (EveryCombinationHeld) if and only if, for all expressions a and b, a equals b in
    the primary algebra exactly when a and b read alike at every state.
 2. The same with B02's sentence written out, as Sib stated it.
note: The forward half is soundness plus completeness: B02 supplies, at some state, any valuation of the finitely
 many distinctions in play. The backward half: were some combination of a finite family held by no state, the
 expression of all those sides at once would read as the blank at every state, yet the algebra cannot equate it to
 the blank. What it does not give: no capacity, cost or realisation; nothing of held forms (holds); not B02's first
 sentence; and the reading of a distinction as a variable is supplied by call 38, not derived. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB02_EachTakesBothSides
import Definitions.Def_LawsOfForm_Canonical
import Theorems.Thm_LawsOfForm_the_primary_algebra_is_complete_two_expressions_are_equal_in_it_exactly_when_they_read_alike_at_every_valuation_the_archives_proof_carried_in_under_call_38

set_option autoImplicit false

open LawsOfForm

namespace APFB02.UnderCall38

theorem eval_congr (ρ ρ' : Nat → Bool) :
    ∀ a : Expr, (∀ x ∈ freeVars a, ρ x = ρ' x) → eval ρ a = eval ρ' a
  | .blank, _ => rfl
  | .var x, h => by simp [eval, h x (by simp [freeVars])]
  | .cross a, h => by simp [eval, eval_congr ρ ρ' a (by simpa [freeVars] using h)]
  | .beside a b, h => by
      simp only [eval]
      rw [eval_congr ρ ρ' a (fun x hx => h x (by simp [freeVars, hx])),
        eval_congr ρ ρ' b (fun x hx => h x (by simp [freeVars, hx]))]

theorem eval_join (ρ : Nat → Bool) : ∀ l : List Expr, eval ρ (join l) = l.any (eval ρ)
  | [] => rfl
  | a :: rest => by simp [join, eval, eval_join ρ rest]

/-- 2. Sib's statement, as she wrote it. -/
theorem sides_held_iff_complete {S : Type} (side : Nat → S → Bool) :
    (∀ (F : Finset Nat) (σ : Nat → Bool), ∃ s : S, ∀ x ∈ F, side x s = σ x) ↔
    (∀ a b : Expr, Algebra a b ↔ ∀ s : S, eval (fun x => side x s) a = eval (fun x => side x s) b) := by
  constructor
  · intro H a b
    rw [LawsOfForm.algebraic_completeness]
    constructor
    · intro hv s
      exact hv _
    · intro hs ρ
      obtain ⟨s, hsF⟩ := H (freeVars a ∪ freeVars b) ρ
      have ha := eval_congr (fun x => side x s) ρ a (fun x hx => hsF x (by simp [hx]))
      have hb := eval_congr (fun x => side x s) ρ b (fun x hx => hsF x (by simp [hx]))
      rw [← ha, ← hb]
      exact hs s
  · intro H F σ
    by_contra hno
    push Not at hno
    let lit : Nat → Expr := fun x => if σ x then Expr.cross (Expr.var x) else Expr.var x
    let m : Expr := Expr.cross (join (F.toList.map lit))
    have hm : ∀ ρ : Nat → Bool, eval ρ m = true ↔ ∀ x ∈ F, ρ x = σ x := by
      intro ρ
      simp only [m, eval, eval_join, Bool.not_eq_true', List.any_eq_false, List.mem_map,
        Finset.mem_toList, forall_exists_index, and_imp]
      constructor
      · intro h x hx
        have := h _ x hx rfl
        simp only [lit] at this
        cases hσ : σ x <;> simp_all [eval]
      · intro h e x hx he
        subst he
        have := h x hx
        simp only [lit]
        cases hσ : σ x <;> simp_all [eval]
    have halg : Algebra m Expr.blank := by
      rw [H]
      intro s
      have : eval (fun x => side x s) m = false := by
        cases hv : eval (fun x => side x s) m
        · rfl
        · obtain ⟨x, hx, hne⟩ := hno s
          exact absurd ((hm _).1 hv x hx) hne
      simpa [eval] using this
    have hv := (LawsOfForm.algebraic_completeness _ _).1 halg σ
    have : eval σ m = true := (hm σ).2 (fun _ _ => rfl)
    simp [eval] at hv
    rw [hv] at this
    exact Bool.false_ne_true this

/-- 1. Under call 38: B02's second sentence, as typed, is exactly what makes the primary algebra decide every
equality of readings at the states. -/
theorem every_combination_held_iff_the_algebra_decides_the_readings {S : Type} (side : Nat → S → Bool) :
    APFB02.EveryCombinationHeld side ↔
    (∀ a b : Expr, Algebra a b ↔ ∀ s : S, eval (fun x => side x s) a = eval (fun x => side x s) b) :=
  sides_held_iff_complete side

end APFB02.UnderCall38
