/-
APFSib.EffectSoundness. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 23:12 Pacific, "Proceed - let's get as far on k2 as we can on this pass".

Source: Paper 5 Supplement v7.33, lines 2701 to 2713, "Effect and measurement soundness": "If completed
physical states are order determining and every physical effect returns a number in [0,1] on every such
state, then every physical effect lies in" the interval from nought to the unit. "Every finite physical
measurement whose effects sum to the unit is therefore a POVM."

What is here, for ANY real vector space with a relation written as an order, any element u standing for
the certain effect, and any set of linear functionals standing for the states.
1. If the states determine the order and each reads u as one, an element that every state reads between
   nought and one lies between nought and u: it is at least nought, and u less it is at least nought.
2. For a finite family summing to u, it is enough that every state reads every member as at least nought:
   then every member lies between nought and u. The upper bound need not be asked.

What is not here. That physical states determine the order: that is the hypothesis, the second form of
clause 11. What the certain effect is, and its typing apart from the identity process (clause 9): here u
is any element. That the family is a measurement of the fragment.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a reading is a
probability.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFSib.EffectSoundness

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [LE A]

/-- 1. Where the states determine the order, an element every state reads between nought and one lies
between nought and the certain effect. -/
theorem where_the_states_determine_the_order_an_effect_read_between_nought_and_one_lies_between_nought_and_the_certain_effect
    (u : A) (Om : Set (A →ₗ[ℝ] ℝ))
    (hdet : ∀ a : A, (∀ ω ∈ Om, 0 ≤ ω a) → 0 ≤ a)
    (hu : ∀ ω ∈ Om, ω u = 1)
    (e : A) (he : ∀ ω ∈ Om, 0 ≤ ω e ∧ ω e ≤ 1) :
    0 ≤ e ∧ 0 ≤ u - e := by
  refine ⟨hdet e fun ω hω => (he ω hω).1, hdet (u - e) fun ω hω => ?_⟩
  rw [map_sub, hu ω hω]
  linarith [(he ω hω).2]

/-- 2. A finite family summing to the certain effect, each member read as at least nought by every
state: every member lies between nought and the certain effect. -/
theorem where_the_states_determine_the_order_a_finite_family_summing_to_the_certain_effect_is_a_positive_resolution
    {ι : Type*} [Fintype ι] (u : A) (Om : Set (A →ₗ[ℝ] ℝ))
    (hdet : ∀ a : A, (∀ ω ∈ Om, 0 ≤ ω a) → 0 ≤ a)
    (e : ι → A) (hsum : ∑ i, e i = u)
    (he : ∀ i, ∀ ω ∈ Om, 0 ≤ ω (e i)) :
    ∀ i, 0 ≤ e i ∧ 0 ≤ u - e i := by
  classical
  intro i
  refine ⟨hdet _ fun ω hω => he i ω hω, hdet _ fun ω hω => ?_⟩
  have h1 : u - e i = ∑ j ∈ Finset.univ.erase i, e j := by
    rw [← hsum, ← Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)]
    abel
  rw [h1, map_sum]
  exact Finset.sum_nonneg fun j _ => he j ω hω

end APFSib.EffectSoundness
