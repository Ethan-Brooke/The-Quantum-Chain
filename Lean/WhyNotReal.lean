/-
Paper 5, examples. Two systems of real numbers share a question that no pair of questions on the parts can see. A rule that gives every answer the same chance holds equal pieces equal and fails
under division. And the smallest numbers for the counting of dimensions.
-/
import EqualPieces
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open Complex Matrix

namespace PaperFive

/-- the real symmetric question on two real systems that is made of the turn of each -/
def hidden : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun p q => !![0, -1; 1, 0] p.1 q.1 * !![0, -1; 1, 0] p.2 q.2

/-- **Real numbers.** It is its own reverse, it is not nothing, and it gives nothing with every product of two questions on the parts. -/
theorem hidden_from_the_parts : hiddenᵀ = hidden ∧ hidden ≠ 0 ∧ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A → Bᵀ = B → ∑ p, ∑ q, hidden p q * (A q.1 p.1 * B q.2 p.2) = 0 := by
  refine ⟨?_, fun h => ?_, fun A B hA hB => ?_⟩
  · ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [hidden, transpose_apply]
  · have := congrFun (congrFun h (0, 0)) (1, 1); simp [hidden] at this
  · have a : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hidden]
    simp [a]; ring

/-- the same chance for every answer, whatever it leaves -/
noncomputable def headcount : ChanceRule where
  chance {ι} _ _ _ := 1 / Fintype.card ι
  nonneg _ _ := by positivity
  whole {ι} _ a h := by
    have : (Fintype.card ι : ℝ) ≠ 0 := by
      intro e
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by exact_mod_cast e)
      exact h (by simp)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self this]

/-- **Counting answers is not counting pieces.** With the same chance for every answer, equal pieces come equally often, and an answer that is divided comes more often than before. -/
theorem headcount_is_not_divided : Equal headcount ∧ ¬ Division headcount := by
  refine ⟨fun _ _ _ _ => rfl, fun d => ?_⟩
  -- the answers leave 1 and 1, and the second is divided into two pieces, one of which leaves nothing
  have h : ∀ b : Bool, ∑ k : Fin (b.toNat + 1), normSq (if k.val = 0 then (1 : ℂ) else 0) = normSq (1 : ℂ) := fun b => by
    rw [Fin.sum_univ_succ]; simp
  have := d (fun b : Bool => Fin (b.toNat + 1)) (fun _ => (1 : ℂ)) (fun x => if x.2.val = 0 then 1 else 0) h false
  change (1 : ℝ) / Fintype.card Bool = ∑ _k : Fin 1, (1 : ℝ) / Fintype.card (Σ b : Bool, Fin (b.toNat + 1)) at this
  rw [Fintype.card_sigma] at this
  simp at this

end PaperFive

#print axioms PaperFive.hidden_from_the_parts
#print axioms PaperFive.headcount_is_not_divided
