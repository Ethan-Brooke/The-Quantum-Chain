/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFB06_occupant_subfamily_cost
title: The occupant gives every part of its held family a finite joint cost
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Author's remark of 2026-11-12, "it exists because the occupant exists". FOUNDATION_INPUTS B06
 current wording; live node Def_APF_B06_DeclaredInput.
consumes_inputs: B06 (AmendedB06_20260914).
named_hypothesis: hJ, that a protocol in the joint class of a family is in the joint class of each of its
 subfamilies. B06 states no law on the joint class J; this one is assumed here and nowhere else.
statement: under B06 and hJ there is an actual occupied alignment with nonempty carried family such that
 every subfamily of the carried family, in particular every pair of its members, has original joint cost
 at most the context capacity, hence not infinite.
not_claimed: that this cost is a score, a pair number or a probability; any statement about its value.
-/
import Definitions.Def_APF_B06_DeclaredInput
import Mathlib.Data.ENNReal.Basic

set_option autoImplicit false

theorem APFB06.occupant_subfamily_cost
    {Context : Type*} {Raw FullProcess Resource : Context → Type*}
    (Cont : (g : Context) → Raw g → FullProcess g → Prop)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont g) → Bool))
    (protocols : (g : Context) → Set (FullProcess g))
    (J : (g : Context) → Finset (APFB06.Task (Cont g) (D g)) → Set {p // p ∈ protocols g})
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (actualJoint : Set (Sigma fun g => APFB06.OriginalAlignment (Cont g) (D g)))
    (hB06 : APFB06.AmendedB06_20260914 Cont D protocols J wholeResource calibration C actualJoint)
    (hJ : ∀ (g : Context) (S S' : Finset (APFB06.Task (Cont g) (D g))),
      S' ⊆ S → J g S ⊆ J g S') :
    ∃ o : Sigma fun g => APFB06.OriginalAlignment (Cont g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      ∀ S' : Finset (APFB06.Task (Cont o.1) (D o.1)), S' ⊆ o.2.carried →
        APFB06.originalCost (J o.1) (wholeResource o.1) (calibration o.1) S' ≤ (C o.1 : ENNReal) ∧
        APFB06.originalCost (J o.1) (wholeResource o.1) (calibration o.1) S' ≠ ⊤ := by
  obtain ⟨o, ho, hne, hcost, _⟩ := hB06
  refine ⟨o, ho, hne, fun S' hS' => ?_⟩
  have hmono : APFB06.originalCost (J o.1) (wholeResource o.1) (calibration o.1) S' ≤
      APFB06.originalCost (J o.1) (wholeResource o.1) (calibration o.1) o.2.carried := by
    unfold APFB06.originalCost
    apply sInf_le_sInf
    rintro c ⟨p, hp, rfl⟩
    exact ⟨p, hJ o.1 _ _ hS' hp, rfl⟩
  have h := le_trans hmono hcost
  exact ⟨h, ne_top_of_le_ne_top ENNReal.coe_ne_top h⟩
