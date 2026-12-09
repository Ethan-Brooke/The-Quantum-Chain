/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFLawsOfForm_readouts_obeying_no_law_besides_the_algebra_are_realized
title: If two-valued readings of a finite set of variables obey no law besides the algebra of the laws of form, every assignment of the set is the reading of some state
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 05:28 Pacific time ("Yes"). The statement is file 1 of the intake
 page of session EthanBrooke-01WrrBvt of 2026-11-25, as that page prints it, WITH THE ARCHIVE'S denote AND
 Realizes WRITTEN OUT; that session's file itself (sha256
 be9f363ba3cef5447e5343b6555899f2e91c7597f7247f257862f49c9f6463cc, as the page gives it) was not seen by
 this seat. The proof is this seat's, after the hand proof that session's first note gives.
 Def_LawsOfForm_Canonical, the archive's file, carried unchanged today.
 Def_APFMark_TheExpressionMarkedAtOneAssignment. FOUNDATION_INPUTS is not consumed.
why_written_out: the archive's Def_APFLawsOfForm_Bridge, which holds denote and Realizes, imports the
 archive's Def_APFPaper1_Foundation, an earlier encoding of the inputs. This tree holds the declared
 forms and must not hold a second encoding beside them (standing rule 15). So the two definitions are
 written out here as they stand in that file: denote r e is fun x => eval (fun n => r n x) e, and
 Realizes r S is that for every b some x has r n x = b n for every n in S.
consumes_inputs: none.
named_hypotheses: none.
statement: (what_a_substitution_evaluates_to)
 (the_algebra_proves_only_what_holds_under_every_assignment) soundness of the algebra, proved here
 because the archive's theorem of that content is not in this tree.
 (a_literal_of_some_mismatch_is_marked_exactly_at_a_mismatch)
 (some_mismatch_is_marked_exactly_where_a_variable_is_read_otherwise)
 (some_mismatch_draws_only_variables_of_the_list)
 (readouts_obeying_no_law_besides_the_algebra_are_realized).
not_claimed: that B02's second sentence, or any input, is derived from the mark; that the readings are
 distinctions of the inputs; the other direction, which is the archive's theorem and is not in this tree.
-/
import Definitions.Def_LawsOfForm_Canonical
import Definitions.Def_APFMark_TheExpressionMarkedAtOneAssignment
import Mathlib.Data.Finset.Sort

set_option autoImplicit false
namespace APFMark
open LawsOfForm

theorem what_a_substitution_evaluates_to (σ : Nat → Expr) (ρ : Nat → Bool) (a : Expr) :
    eval ρ (subst σ a) = eval (fun n => eval ρ (σ n)) a := by
  induction a with
  | blank => rfl
  | var x => rfl
  | cross a ih => simp only [subst, eval, ih]
  | beside a1 a2 ih1 ih2 => simp only [subst, eval, ih1, ih2]

theorem the_algebra_proves_only_what_holds_under_every_assignment {a b : Expr}
    (h : Algebra a b) : ∀ ρ : Nat → Bool, eval ρ a = eval ρ b := by
  unfold Algebra at h
  induction h with
  | refl a => intro ρ; rfl
  | symm _ ih => intro ρ; exact (ih ρ).symm
  | trans _ _ ih1 ih2 => intro ρ; exact (ih1 ρ).trans (ih2 ρ)
  | assoc a b c => intro ρ; simp only [eval, Bool.or_assoc]
  | comm a b => intro ρ; simp only [eval]; exact Bool.or_comm _ _
  | unit a => intro ρ; simp only [eval, Bool.false_or]
  | cross _ ih => intro ρ; simp only [eval, ih ρ]
  | left c _ ih => intro ρ; simp only [eval, ih ρ]
  | right a _ ih => intro ρ; simp only [eval, ih ρ]
  | position_rule _ a =>
    intro ρ
    simp only [positionL, eval]
    cases eval ρ a <;> rfl
  | transposition_rule _ a b r =>
    intro ρ
    simp only [transpositionL, transpositionR, eval]
    cases eval ρ a <;> cases eval ρ b <;> cases eval ρ r <;> rfl
  | replacement σ _ ih =>
    intro ρ
    rw [what_a_substitution_evaluates_to, what_a_substitution_evaluates_to]
    exact ih _

theorem a_literal_of_some_mismatch_is_marked_exactly_at_a_mismatch (ρ b : Nat → Bool) (n : Nat) :
    eval ρ (if b n then Expr.cross (Expr.var n) else Expr.var n) = true ↔ ρ n ≠ b n := by
  cases hb : b n <;> cases hr : ρ n <;> simp [eval, hr]

theorem some_mismatch_is_marked_exactly_where_a_variable_is_read_otherwise (ρ b : Nat → Bool)
    (l : List Nat) : eval ρ (someMismatch b l) = true ↔ ∃ n ∈ l, ρ n ≠ b n := by
  induction l with
  | nil => simp [someMismatch, eval]
  | cons n rest ih =>
    show (eval ρ (if b n then Expr.cross (Expr.var n) else Expr.var n) ||
      eval ρ (someMismatch b rest)) = true ↔ ∃ m ∈ n :: rest, ρ m ≠ b m
    rw [Bool.or_eq_true, a_literal_of_some_mismatch_is_marked_exactly_at_a_mismatch, ih]
    constructor
    · rintro (h | ⟨m, hm, hne⟩)
      · exact ⟨n, List.mem_cons.mpr (Or.inl rfl), h⟩
      · exact ⟨m, List.mem_cons.mpr (Or.inr hm), hne⟩
    · rintro ⟨m, hm, hne⟩
      rcases List.mem_cons.mp hm with hmn | hm'
      · rw [hmn] at hne
        exact Or.inl hne
      · exact Or.inr ⟨m, hm', hne⟩

theorem some_mismatch_draws_only_variables_of_the_list (b : Nat → Bool) (l : List Nat) :
    ∀ n, n ∈ freeVars (someMismatch b l) → n ∈ l := by
  induction l with
  | nil =>
    intro n hn
    simp [someMismatch, freeVars] at hn
  | cons m rest ih =>
    intro n hn
    have hn' : n ∈ freeVars (if b m then Expr.cross (Expr.var m) else Expr.var m) ∪
        freeVars (someMismatch b rest) := hn
    rcases Finset.mem_union.mp hn' with h1 | h1
    · have e : n = m := by
        cases hb : b m <;> simpa [hb, freeVars] using h1
      exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (ih n h1))

end APFMark

namespace APFLawsOfForm
open LawsOfForm APFMark

theorem readouts_obeying_no_law_besides_the_algebra_are_realized {Ω : Type}
    (r : Nat → Ω → Bool) (S : Finset Nat)
    (h : ∀ e f : Expr, freeVars e ⊆ S → freeVars f ⊆ S →
      (fun x => eval (fun n => r n x) e) = (fun x => eval (fun n => r n x) f) → Algebra e f) :
    ∀ b : Nat → Bool, ∃ x : Ω, ∀ n ∈ S, r n x = b n := by
  intro b
  by_contra hno
  have hmis : ∀ x : Ω, eval (fun n => r n x) (someMismatch b S.toList) = true := by
    intro x
    rw [some_mismatch_is_marked_exactly_where_a_variable_is_read_otherwise]
    by_contra hc
    apply hno
    refine ⟨x, fun n hn => ?_⟩
    by_contra hne
    exact hc ⟨n, Finset.mem_toList.mpr hn, hne⟩
  have hden : (fun x => eval (fun n => r n x) (exactlyAt b S.toList)) =
      (fun x => eval (fun n => r n x) Expr.blank) := by
    funext x
    show (!(eval (fun n => r n x) (someMismatch b S.toList))) = false
    rw [hmis x]
    rfl
  have hfv : freeVars (exactlyAt b S.toList) ⊆ S := by
    intro n hn
    exact Finset.mem_toList.mp (some_mismatch_draws_only_variables_of_the_list b S.toList n hn)
  have hfb : freeVars Expr.blank ⊆ S := by
    intro n hn
    simp [freeVars] at hn
  have hsound := the_algebra_proves_only_what_holds_under_every_assignment
    (h (exactlyAt b S.toList) Expr.blank hfv hfb hden) b
  have hb : eval b (someMismatch b S.toList) = false := by
    cases hv : eval b (someMismatch b S.toList) with
    | false => rfl
    | true =>
      obtain ⟨n, _, hne⟩ :=
        (some_mismatch_is_marked_exactly_where_a_variable_is_read_otherwise b b S.toList).mp hv
      exact absurd rfl hne
  have ht : eval b (exactlyAt b S.toList) = true := by
    show (!(eval b (someMismatch b S.toList))) = true
    rw [hb]
    rfl
  rw [ht] at hsound
  have h2 : (true : Bool) = false := hsound
  exact Bool.noConfusion h2

end APFLawsOfForm
