/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: LawsOfForm_the_primary_algebra_is_complete_two_expressions_are_equal_in_it_exactly_when_they_read_alike_at_every_valuation_the_archives_proof_carried_in_under_call_38
title: The primary algebra is complete: two expressions are equal in it exactly when they read alike at every
 valuation. The archive's proof, carried in under call 38
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The archive's Laws of Form series, LawsOfForm.algebraic_completeness (Chapter 9, theorem 17
 of the book), its solution file as Sib sent it in MSG 205 (sha256 e8413a12…e808). The author to this seat,
 2026-12-06 16:15 Pacific: "See note from CB I approve as directed" (record 127), with Sib's relay of his 16:06
 words, "I agree with these calls let's proceed as advised": call 38, yes.
status: PROVED, at two seats: Sib's second build of the archive's series, and this seat's build of this file. Copied: the proof text
 is the solution's from interp_subst on, unchanged, except that its local Decidable instance is written as a local
 attribute (Classical.propDecidable, the same instance), and its final theorem carries the archive's name.
statement: for all expressions a and b, Algebra a b if and only if Valid a b (eval agrees at every valuation).
note: Soundness by reading the initials at every valuation; completeness through the quotient of the definitions
 file and Mathlib's prime ideal separation in a distributive lattice. Needed by the row of this pass on B02. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_TheAlgebraModuloItsEqualitiesIsABooleanAlgebra

set_option autoImplicit false

namespace LawsOfForm.Proof

theorem interp_subst (c : Bool → Bool) (ρ : Nat → Bool) (σ : Nat → Expr) (e : Expr) :
    interp c ρ (subst σ e) = interp c (fun n => interp c ρ (σ n)) e := by
  induction e with
  | blank => rfl
  | var n => rfl
  | cross a ih => simp only [subst, interp, ih]
  | beside a b iha ihb => simp only [subst, interp, iha, ihb]

theorem model_sound (c : Bool → Bool) (p t : Bool)
    (hp : p = true → ∀ a, c (c a || a) = false)
    (ht : t = true → ∀ a b r, c (c (a || r) || c (b || r)) = (c (c a || c b) || r))
    {a b : Expr} (h : AlgebraBy p t a b) : ∀ ρ, interp c ρ a = interp c ρ b := by
  induction h with
  | refl => intro ρ; rfl
  | symm h ih => intro ρ; exact (ih ρ).symm
  | trans h k ih ik => intro ρ; exact (ih ρ).trans (ik ρ)
  | assoc a b d => intro ρ; simp only [interp, Bool.or_assoc]
  | comm a b => intro ρ; simp only [interp, Bool.or_comm]
  | unit a => intro ρ; simp only [interp, Bool.false_or]
  | cross h ih => intro ρ; simp only [interp, ih]
  | left d h ih => intro ρ; simp only [interp, ih]
  | right a h ih => intro ρ; simp only [interp, ih]
  | position_rule h a => intro ρ; exact hp h _
  | transposition_rule h a b r => intro ρ; exact ht h _ _ _
  | replacement σ h ih => intro ρ; simp only [interp_subst]; exact ih _

theorem interp_not (ρ : Nat → Bool) (e : Expr) : interp Bool.not ρ e = eval ρ e := by
  induction e with
  | blank => rfl
  | var n => rfl
  | cross a ih => simp only [interp, eval, ih]
  | beside a b iha ihb => simp only [interp, eval, iha, ihb]

theorem sound {a b : Expr} (h : Algebra a b) : Valid a b := by
  have hp : ∀ a : Bool, (!(!a || a)) = false := by decide
  have ht : ∀ a b r : Bool, (!(!(a || r) || !(b || r))) = (!(!a || !b) || r) := by decide
  intro ρ
  simpa only [interp_not] using model_sound Bool.not true true (fun _ => hp) (fun _ => ht) h ρ

theorem eval_subst (ρ : Nat → Bool) (σ : Nat → Expr) (e : Expr) :
    eval ρ (subst σ e) = eval (fun n => eval ρ (σ n)) e := by
  simpa only [interp_not] using interp_subst Bool.not ρ σ e

end LawsOfForm.Proof

set_option autoImplicit false
namespace LawsOfForm.Proof
open Order
attribute [local instance] Classical.propDecidable

theorem ideal_eval (J : Ideal Q) (hJ : J.IsPrime) (e : Expr) :
    eval (fun n => decide (q (.var n) ∉ J)) e = decide (q e ∉ J) := by
  classical
  induction e with
  | blank => simp [eval]
  | var n => rfl
  | cross e ih =>
      simp only [eval, ih, q_cross]
      have hc : (q e)ᶜ ∉ J ↔ q e ∈ J := by
        constructor
        · intro h; exact hJ.mem_or_compl_mem.resolve_right h
        · intro h hn; exact hJ.toIsProper.notMem_of_compl_mem hn h
      by_cases h : q e ∈ J <;> simp [hc, h]
  | beside a b iha ihb =>
      simp only [eval, iha, ihb, q_beside, Ideal.sup_mem_iff]
      by_cases ha : q a ∈ J <;> by_cases hb : q b ∈ J <;> simp [ha, hb]

theorem valid_le {a b : Expr} (h : Valid a b) : q a ≤ q b := by
  classical
  by_contra hn
  have hd : Disjoint (PFilter.principal (q a) : Set Q) (Ideal.principal (q b) : Set Q) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (le_trans (PFilter.mem_principal.mp hx) (Ideal.mem_principal.mp hy))
  obtain ⟨J, hJ, hi, hf⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  have hb : q b ∈ J := hi Ideal.mem_principal_self
  have ha : q a ∉ J := fun ha => Set.disjoint_left.mp hf (PFilter.mem_principal.mpr le_rfl) ha
  have he := h (fun n => decide (q (.var n) ∉ J))
  rw [ideal_eval J hJ a, ideal_eval J hJ b] at he
  simp [ha, hb] at he

theorem complete {a b : Expr} (h : Valid a b) : Algebra a b := by
  apply q_eq.mp
  exact le_antisymm (valid_le h) (valid_le (fun ρ => (h ρ).symm))


end LawsOfForm.Proof

open LawsOfForm in
/-- The archive's `LawsOfForm.algebraic_completeness`: the primary algebra is complete. -/
theorem LawsOfForm.algebraic_completeness (a b : Expr) : Algebra a b ↔ Valid a b :=
  ⟨LawsOfForm.Proof.sound, LawsOfForm.Proof.complete⟩
