/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper1_support_novel_bridge
title: A distinction whose verdict is not fixed by what any near-cheapest protocol for a family maintains is support-novel over that family
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28: def:physical-distinction (1745-1750, a distinction is a separator with
 values 0 and 1), def:record-support-rank (2624, support novelty), rem:cost-monotonicity-model (2313, a
 filter "cannot create a separator that was not already maintained by the source register"), and the remark
 at 1824 ("a derived discriminator reading a digit of an already-maintained record": the increment vanishes).
consumes_inputs: none. CONDITIONAL on hsound, a law on the source data that the Lean form of `sufficient`
 does not carry: records sufficient to realize a distinction fix its verdict.
statement: (supportNovel_of_unfixed_verdict) let records sufficient for d fix the verdict of d. If, for some
 positive eta, every protocol that serves S at a bill no more than eta above the family cost of S has two
 states that agree on every record it maintains and differ in the verdict of d, then d is support-novel
 over S.
not_claimed: hsound for the original source data; that near-cheapest protocols for a given family maintain
 nothing that separates more than the family does.
-/
import Definitions.Def_APFPaper1_FamilyCost

set_option autoImplicit false
namespace APFPaper1.Source

theorem supportNovel_of_unfixed_verdict {D P R Record Ω Val : Type*}
    (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (reads : P → Record → Ω → Val) (verdict : D → Ω → Prop) (S : Finset D) (d : D)
    (hsound : ∀ (p : P) (sigma : Set Record), sufficient p sigma d →
      ∀ x y : Ω, (∀ r ∈ sigma, reads p r x = reads p r y) → (verdict d x ↔ verdict d y))
    (eta : ℝ) (heta : 0 < eta)
    (hunfixed : ∀ p : P,
      (∀ e ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma) →
      (calibration (wholeResource p) : ℝ) ≤
        familyCost wholeResource calibration maintained sufficient usesToRealize S + eta →
      ∃ x y : Ω, (∀ r ∈ maintained p, reads p r x = reads p r y) ∧ ¬ (verdict d x ↔ verdict d y)) :
    supportNovel wholeResource calibration maintained sufficient usesToRealize S d :=
  ⟨eta, heta, fun p hserve hbill ⟨sigma, hsub, hsuf⟩ => by
    obtain ⟨x, y, hagree, hne⟩ := hunfixed p hserve hbill
    exact hne (hsound p sigma hsuf x y (fun r hr => hagree r (hsub hr)))⟩

end APFPaper1.Source
