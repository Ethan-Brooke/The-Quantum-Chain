/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: LawsOfForm_the_relation_of_two_variables_draws_each_of_them_twice
title: In the algebra of the laws of form, an expression that reads whether two variables differ draws each of them at least twice
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 05:28 Pacific time ("Yes"). The statement is file 3 of the intake
 page of session EthanBrooke-01WrrBvt of 2026-11-25, as that page prints it; that session's file itself
 (sha256 b8ce819acb5c8a00ec16dc2d1493cb792a528124bef1bc24fde6f45de3dba0df, as the page gives it) was not
 seen by this seat. The proof is this seat's, from the theorem that a variable drawn once is read one
 way. FOUNDATION_INPUTS is not consumed.
consumes_inputs: none.
named_hypotheses: none.
statement: (the_relation_of_two_variables_draws_each_of_them_twice).
not_claimed: that this is what B06 means by "irreducibly joint"; anything about the inputs; anything about
 the relation "the same", which is this one crossed and is not stated here.
-/
import Theorems.Thm_LawsOfForm_a_variable_drawn_once_is_read_one_way

set_option autoImplicit false
namespace LawsOfForm

theorem the_relation_of_two_variables_draws_each_of_them_twice (x y : Nat) (hxy : x ≠ y)
    (e : Expr) (he : ∀ ρ : Nat → Bool, eval ρ e = (ρ x != ρ y)) :
    2 ≤ occurrences x e ∧ 2 ≤ occurrences y e := by
  have key : ∀ (u v : Nat), u ≠ v → (∀ ρ : Nat → Bool, eval ρ e = (ρ u != ρ v)) →
      2 ≤ occurrences u e := by
    intro u v huv hev
    by_contra hlt
    have hle : occurrences u e ≤ 1 := by omega
    rcases a_variable_drawn_once_is_read_one_way u e hle with hu | hd
    · have h1 := hu (fun _ => true)
      rw [hev, hev] at h1
      simp [Ne.symm huv] at h1
    · have h1 := hd (fun _ => false)
      rw [hev, hev] at h1
      simp [Ne.symm huv] at h1
  exact ⟨key x y hxy he, key y x (Ne.symm hxy) (fun ρ => by rw [he ρ, bne_comm])⟩

end LawsOfForm
