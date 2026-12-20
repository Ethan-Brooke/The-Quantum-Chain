/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_full_B01_input_gives_every_subsequent_physical_law_including_its_domain_a_unique_value_on_each_object
title: Every original physical law for a fixed subsequent experiment descends with its domain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Every original physical law for a fixed subsequent experiment descends with its domain. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFB01_readout_binding
import Theorems.Thm_APFSib_on_the_approved_B01_profile_the_predictors_states_are_residuals_one_object_is_one_profile_one_residual_stays_one_and_on_finitely_many_objects_no_merger_is_reversal
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Seeker.Prediction312

open APFB01

variable {X P F R O A Q V : Type}
  {profile : X → P → Prop} {truth : F → X → Prop} {readout : R → X → Prop}
  {result : O → X → Prop} {admission : A → X → Prop}

/-- A physical experiment may include an arbitrary intervening word and a specified outcome.
The graph identification names physical facts. No invariance of the assigned value is a premise.
The absent value is different from every value, including a probability of zero. -/
theorem physical
    (h : APF_B01_DeclaredInput profile truth readout result admission)
    (law : X → Q → Option V)
    (graph : ∀ q a, ∃ f, ∀ x, truth f x ↔ law x q = some a)
    {x y : X} (same : profile x = profile y) : law x = law y := by
  funext q
  have e (a : V) : law x q = some a ↔ law y q = some a := by
    obtain ⟨f,hf⟩ := graph q a
    exact (hf x).symm.trans (((descends_iff_respects profile (truth f)).mp
      (h.1 f) x y same).trans (hf y))
  cases hx : law x q with
  | some a => exact ((e a).mp hx).symm
  | none =>
    cases hy : law y q with
    | none => rfl
    | some a => exact hx.symm.trans ((e a).mpr hy)

/-- Once the physical probabilities are given at source, there is exactly one factorization.
This is uniqueness of the function representing this law, not a choice of law. -/
theorem predictor
    (h : APF_B01_DeclaredInput profile truth readout result admission)
    (law : X → Q → Option ℝ)
    (graph : ∀ q a, ∃ f, ∀ x, truth f x ↔ law x q = some a) :
    ∃! p : PhysicalState profile → Q → Option ℝ,
      ∀ x, p (physicalClass profile x) = law x := by
  refine ⟨Quot.lift law (fun _ _ e => physical h law graph e),fun _ => rfl,?_⟩
  intro p hp
  funext c
  exact Quot.inductionOn c hp

end Seeker.Prediction312
