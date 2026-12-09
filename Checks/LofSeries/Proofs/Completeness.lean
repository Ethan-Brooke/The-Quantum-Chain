import Proofs.AlgebraCore
import Proofs.Semantics
import Mathlib.Order.PrimeSeparator

set_option autoImplicit false
namespace LawsOfForm.Proof
open Order
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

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
