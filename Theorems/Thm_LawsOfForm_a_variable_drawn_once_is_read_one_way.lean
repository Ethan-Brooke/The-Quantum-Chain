/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: LawsOfForm_a_variable_drawn_once_is_read_one_way
title: In the algebra of the laws of form, an expression in which a variable is drawn at most once reads that variable one way: marking it never unmarks the expression, or never marks it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 05:28 Pacific time ("Yes"). The statement is file 2 of the intake
 page of session EthanBrooke-01WrrBvt of 2026-11-25, as that page prints it; that session's file itself
 (sha256 f5f3b125d9aad216e05f5a630ef079ac9ed5aa91562cbe853092fe9e4b382189, as the page gives it) was not
 seen by this seat. The proof is this seat's. Def_LawsOfForm_Canonical, the archive's file, carried
 unchanged today (sha256 afac13ea4b89b7dd8fc478bf32528c8294205e14c582710b0fcefed64e634be9).
 FOUNDATION_INPUTS is not consumed.
consumes_inputs: none.
named_hypotheses: none.
statement: (a_variable_not_drawn_is_not_read) (a_variable_drawn_once_is_read_one_way).
not_claimed: anything about the inputs; that a variable is a distinction of the inputs; that drawing a
 variable once is keeping one record.
-/
import Definitions.Def_LawsOfForm_Canonical

set_option autoImplicit false
namespace LawsOfForm

theorem a_variable_not_drawn_is_not_read (x : Nat) (e : Expr) (h : occurrences x e = 0)
    (ρ : Nat → Bool) (u v : Bool) :
    eval (fun n => if n = x then u else ρ n) e = eval (fun n => if n = x then v else ρ n) e := by
  induction e with
  | blank => rfl
  | var y =>
    by_cases hy : y = x
    · exfalso
      simp [occurrences, hy] at h
    · simp [eval, hy]
  | cross a ih =>
    simp only [eval]
    rw [ih h]
  | beside a1 a2 ih1 ih2 =>
    have h' : occurrences x a1 + occurrences x a2 = 0 := h
    simp only [eval]
    rw [ih1 (by omega), ih2 (by omega)]

theorem a_variable_drawn_once_is_read_one_way (x : Nat) (e : Expr)
    (h : occurrences x e ≤ 1) :
    (∀ ρ : Nat → Bool,
      eval (fun n => if n = x then false else ρ n) e = true →
      eval (fun n => if n = x then true else ρ n) e = true) ∨
    (∀ ρ : Nat → Bool,
      eval (fun n => if n = x then true else ρ n) e = true →
      eval (fun n => if n = x then false else ρ n) e = true) := by
  induction e with
  | blank => exact Or.inl (fun _ h1 => h1)
  | var y =>
    by_cases hy : y = x
    · exact Or.inl (fun ρ _ => by simp [eval, hy])
    · exact Or.inl (fun ρ h1 => by simpa [eval, hy] using h1)
  | cross a ih =>
    rcases ih h with hu | hd
    · refine Or.inr (fun ρ h1 => ?_)
      simp only [eval, Bool.not_eq_true'] at h1 ⊢
      cases hF : eval (fun n => if n = x then false else ρ n) a with
      | false => rfl
      | true =>
        rw [hu ρ hF] at h1
        exact absurd h1 (by decide)
    · refine Or.inl (fun ρ h1 => ?_)
      simp only [eval, Bool.not_eq_true'] at h1 ⊢
      cases hT : eval (fun n => if n = x then true else ρ n) a with
      | false => rfl
      | true =>
        rw [hd ρ hT] at h1
        exact absurd h1 (by decide)
  | beside a1 a2 ih1 ih2 =>
    have h' : occurrences x a1 + occurrences x a2 ≤ 1 := h
    by_cases h2 : occurrences x a2 = 0
    · have e2 := fun ρ => a_variable_not_drawn_is_not_read x a2 h2 ρ false true
      rcases ih1 (by omega) with hu | hd
      · refine Or.inl (fun ρ h1 => ?_)
        simp only [eval, Bool.or_eq_true] at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl (hu ρ h1)
        · exact Or.inr (by rw [← e2 ρ]; exact h1)
      · refine Or.inr (fun ρ h1 => ?_)
        simp only [eval, Bool.or_eq_true] at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl (hd ρ h1)
        · exact Or.inr (by rw [e2 ρ]; exact h1)
    · have h1' : occurrences x a1 = 0 := by omega
      have e1 := fun ρ => a_variable_not_drawn_is_not_read x a1 h1' ρ false true
      rcases ih2 (by omega) with hu | hd
      · refine Or.inl (fun ρ h1 => ?_)
        simp only [eval, Bool.or_eq_true] at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl (by rw [← e1 ρ]; exact h1)
        · exact Or.inr (hu ρ h1)
      · refine Or.inr (fun ρ h1 => ?_)
        simp only [eval, Bool.or_eq_true] at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl (by rw [e1 ρ]; exact h1)
        · exact Or.inr (hd ρ h1)

end LawsOfForm
