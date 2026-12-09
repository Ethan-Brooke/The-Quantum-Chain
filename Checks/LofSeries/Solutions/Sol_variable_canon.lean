import Definitions.Def_LawsOfForm_Canonical
import Theorems.Thm_LawsOfForm_algebraic_completeness



set_option autoImplicit false
set_option autoImplicit false
namespace LawsOfForm.VariableProof

theorem occ_zero (v : Nat) (c e : Expr) (hc : occurrences v c = 0) :
    occurrences v (replaceVar v c e) = 0 := by
  unfold replaceVar
  induction e with
  | blank => rfl
  | var y => by_cases h : y = v <;> simp [subst, occurrences, h, hc]
  | cross a ih => exact ih
  | beside a b iha ihb => simp only [subst, occurrences, iha, ihb, Nat.zero_add]

theorem vars_sub (v : Nat) (c e : Expr) (hc : freeVars c = ∅) :
    freeVars (replaceVar v c e) ⊆ freeVars e := by
  unfold replaceVar
  induction e with
  | blank => exact Finset.Subset.refl _
  | var y => by_cases h : y = v <;> simp [subst, freeVars, h, hc]
  | cross a ih => exact ih
  | beside a b iha ihb => exact Finset.union_subset_union iha ihb

theorem missing (v : Nat) (e : Expr) (h : v ∉ freeVars e) : occurrences v e = 0 := by
  induction e with
  | blank => rfl
  | var y => simp [freeVars] at h; simp [occurrences, Ne.symm h]
  | cross a ih => exact ih h
  | beside a b iha ihb =>
      simp only [freeVars, Finset.mem_union, not_or] at h
      simp only [occurrences, iha h.1, ihb h.2, Nat.zero_add]

theorem same (ρ : Nat → Bool) (x : Nat) (v : Expr) (hv : eval ρ v = ρ x) (e : Expr) :
    eval ρ (replaceVar x v e) = eval ρ e := by
  unfold replaceVar
  induction e with
  | blank => rfl
  | var y =>
      by_cases h : y = x
      · subst y; simpa [subst, eval] using hv
      · simp [subst, eval, h]
  | cross a ih => simp only [subst, eval, ih]
  | beside a b iha ihb => simp only [subst, eval, iha, ihb]

theorem canon (e : Expr) (v : Nat) :
    ∃ f : Expr, Algebra e f ∧ occurrences v f ≤ 2 ∧ freeVars f ⊆ freeVars e := by
  by_cases hv : v ∈ freeVars e
  · let e0 := replaceVar v .blank e
    let e1 := replaceVar v eMarked e
    let f := Expr.beside (.cross (.beside (.cross (.var v)) (.cross e1)))
      (.cross (.beside (.var v) (.cross e0)))
    refine ⟨f, ?_, ?_, ?_⟩
    · apply (LawsOfForm.algebraic_completeness _ _).2
      intro ρ
      cases h : ρ v with
      | false =>
          have he := same ρ v .blank h.symm e
          simp [f, e0, eval, h, he]
      | true =>
          have he := same ρ v eMarked h.symm e
          simp [f, e1, eval, h, he]
    · have h0 := occ_zero v .blank e rfl
      have h1 := occ_zero v eMarked e rfl
      simp [f, e0, e1, occurrences, h0, h1]
    · have h0 := vars_sub v .blank e rfl
      have h1 := vars_sub v eMarked e rfl
      simp only [f, freeVars]
      exact Finset.union_subset
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hv) h1)
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hv) h0)
  · exact ⟨e, AlgebraBy.refl e, by rw [missing v e hv]; exact Nat.zero_le 2, Finset.Subset.refl _⟩

end LawsOfForm.VariableProof
open LawsOfForm

theorem solution (e : Expr) (v : Nat) :
  ∃ f : Expr, Algebra e f ∧ occurrences v f ≤ 2 ∧ freeVars f ⊆ freeVars e := by
  exact LawsOfForm.VariableProof.canon e v

#print axioms solution
