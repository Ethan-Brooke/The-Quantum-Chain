/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_even_all_positive_effect_tests_can_leave_two_different_normalized_probability_laws
title: Two positive normalized binary laws have identical support on every nonnegative effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Two positive normalized binary laws have identical support on every nonnegative effect. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_B01_input_gives_every_subsequent_physical_law_including_its_domain_a_unique_value_on_each_object
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Seeker.Prediction312

/-- The two laws put mass one third or two thirds on the first outcome.
The same experiment can be offered everywhere on an arbitrary profile domain. -/
theorem support {X P : Type} (profile : X → P → Prop) :
    ∃ L R : ℝ → ℝ → ℝ,
      (L 1 1 = 1 ∧ R 1 1 = 1) ∧ L 1 0 ≠ R 1 0 ∧
      (∀ a b c d, L (a+c) (b+d) = L a b + L c d ∧
                  R (a+c) (b+d) = R a b + R c d) ∧
      (∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ L a b ∧ 0 ≤ R a b ∧
        (0 < L a b ↔ 0 < R a b)) ∧
      (∀ a b, APFB01.Descends profile (fun _ => 0 < L a b) ∧
              APFB01.Descends profile (fun _ => 0 < R a b)) := by
  refine ⟨fun a b => (a+2*b)/3,fun a b => (2*a+b)/3,?_,?_,?_,?_,?_⟩
  · norm_num
  · norm_num
  · intro a b c d
    constructor <;> ring
  · intro a b ha hb
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> intro hp <;> linarith
  · intro a b
    exact ⟨⟨fun _ => 0 < (a+2*b)/3,fun _ => Iff.rfl⟩,
      ⟨fun _ => 0 < (2*a+b)/3,fun _ => Iff.rfl⟩⟩

end Seeker.Prediction312
