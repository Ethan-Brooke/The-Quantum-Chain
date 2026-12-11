/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper1_Perturbation_margins
title: The dichotomy, and what the pair's margin can be
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Def_APFPaper1_Perturbation.
consumes_inputs: none. CONDITIONAL on supplied perturbation data.
statement: (separable_or_irreduciblyJoint, not_separable_of_irreduciblyJoint) every pair is in exactly one of
 the two branches. (pairMargin_nonneg) the pair's margin is nonnegative when some perturbation breaks the
 pair. (pairMargin_le_margin_left, _right) if member threats count, the pair's margin is at most each
 member's margin. (pairMargin_eq_min_of_separable) in the separable branch the pair's margin is exactly the
 smaller member margin. (irreduciblyJoint_of_weak_joint_threat) a perturbation that breaks the pair and is
 weaker than both member margins makes the pair irreducibly joint, and the pair's margin is then strictly
 below both member margins.
not_claimed: that any interface has such a perturbation; that the pair's margin takes more than one value
 across pairs, or fills an interval; that it can be changed by an admissible process; that it is a score.
-/
import Definitions.Def_APFPaper1_Perturbation
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false
namespace APFPaper1.Perturbation

universe uD uT
variable {D : Type uD} {T : Type uT}

theorem separable_or_irreduciblyJoint (breaks : T → D → Prop) (breaksPair : T → D → D → Prop)
    (d1 d2 : D) : Separable breaks breaksPair d1 d2 ∨ IrreduciblyJoint breaks breaksPair d1 d2 := by
  by_cases h : Separable breaks breaksPair d1 d2
  · exact Or.inl h
  · right
    unfold Separable at h
    obtain ⟨t, ht⟩ := not_forall.mp h
    obtain ⟨hb, hn⟩ := Classical.not_imp.mp ht
    exact ⟨t, hb, fun h1 => hn (Or.inl h1), fun h2 => hn (Or.inr h2)⟩

theorem not_separable_of_irreduciblyJoint (breaks : T → D → Prop) (breaksPair : T → D → D → Prop)
    (d1 d2 : D) (h : IrreduciblyJoint breaks breaksPair d1 d2) :
    ¬ Separable breaks breaksPair d1 d2 := by
  intro hs
  obtain ⟨t, hb, h1, h2⟩ := h
  rcases hs t hb with h | h
  · exact h1 h
  · exact h2 h

private theorem bddBelow_strengths (strength : T → NNReal) (P : T → Prop) :
    BddBelow {s : ℝ | ∃ t, P t ∧ (strength t : ℝ) = s} :=
  ⟨0, by rintro s ⟨t, _, rfl⟩; exact NNReal.coe_nonneg _⟩

theorem pairMargin_nonneg (strength : T → NNReal) (breaksPair : T → D → D → Prop) (d1 d2 : D)
    (hne : ∃ t, breaksPair t d1 d2) : 0 ≤ pairMargin strength breaksPair d1 d2 := by
  obtain ⟨t, ht⟩ := hne
  exact le_csInf ⟨_, t, ht, rfl⟩ (by rintro s ⟨u, _, rfl⟩; exact NNReal.coe_nonneg _)

theorem pairMargin_le_margin_left (strength : T → NNReal) (breaks : T → D → Prop)
    (breaksPair : T → D → D → Prop) (d1 d2 : D)
    (hcount : MemberThreatsCount breaks breaksPair d1 d2) (hne : ∃ t, breaks t d1) :
    pairMargin strength breaksPair d1 d2 ≤ margin strength breaks d1 := by
  obtain ⟨t, ht⟩ := hne
  refine csInf_le_csInf (bddBelow_strengths strength _) ⟨_, t, ht, rfl⟩ ?_
  rintro s ⟨u, hu, rfl⟩
  exact ⟨u, hcount u (Or.inl hu), rfl⟩

theorem pairMargin_le_margin_right (strength : T → NNReal) (breaks : T → D → Prop)
    (breaksPair : T → D → D → Prop) (d1 d2 : D)
    (hcount : MemberThreatsCount breaks breaksPair d1 d2) (hne : ∃ t, breaks t d2) :
    pairMargin strength breaksPair d1 d2 ≤ margin strength breaks d2 := by
  obtain ⟨t, ht⟩ := hne
  refine csInf_le_csInf (bddBelow_strengths strength _) ⟨_, t, ht, rfl⟩ ?_
  rintro s ⟨u, hu, rfl⟩
  exact ⟨u, hcount u (Or.inr hu), rfl⟩

theorem pairMargin_eq_min_of_separable (strength : T → NNReal) (breaks : T → D → Prop)
    (breaksPair : T → D → D → Prop) (d1 d2 : D)
    (hsep : Separable breaks breaksPair d1 d2)
    (hcount : MemberThreatsCount breaks breaksPair d1 d2)
    (hne1 : ∃ t, breaks t d1) (hne2 : ∃ t, breaks t d2) :
    pairMargin strength breaksPair d1 d2 =
      min (margin strength breaks d1) (margin strength breaks d2) := by
  apply le_antisymm
  · exact le_min (pairMargin_le_margin_left strength breaks breaksPair d1 d2 hcount hne1)
      (pairMargin_le_margin_right strength breaks breaksPair d1 d2 hcount hne2)
  · obtain ⟨t, ht⟩ := hne1
    refine le_csInf ⟨_, t, hcount t (Or.inl ht), rfl⟩ ?_
    rintro s ⟨u, hu, rfl⟩
    rcases hsep u hu with h | h
    · exact le_trans (min_le_left _ _)
        (csInf_le (bddBelow_strengths strength _) ⟨u, h, rfl⟩)
    · exact le_trans (min_le_right _ _)
        (csInf_le (bddBelow_strengths strength _) ⟨u, h, rfl⟩)

theorem irreduciblyJoint_of_weak_joint_threat (strength : T → NNReal) (breaks : T → D → Prop)
    (breaksPair : T → D → D → Prop) (d1 d2 : D) (t : T)
    (hpair : breaksPair t d1 d2)
    (h1 : (strength t : ℝ) < margin strength breaks d1)
    (h2 : (strength t : ℝ) < margin strength breaks d2) :
    IrreduciblyJoint breaks breaksPair d1 d2 ∧
      pairMargin strength breaksPair d1 d2 < margin strength breaks d1 ∧
      pairMargin strength breaksPair d1 d2 < margin strength breaks d2 := by
  have hle : pairMargin strength breaksPair d1 d2 ≤ (strength t : ℝ) :=
    csInf_le (bddBelow_strengths strength _) ⟨t, hpair, rfl⟩
  refine ⟨⟨t, hpair, fun hb => ?_, fun hb => ?_⟩, lt_of_le_of_lt hle h1, lt_of_le_of_lt hle h2⟩
  · exact absurd (csInf_le (bddBelow_strengths strength _) ⟨t, hb, rfl⟩) (not_le.mpr h1)
  · exact absurd (csInf_le (bddBelow_strengths strength _) ⟨t, hb, rfl⟩) (not_le.mpr h2)

end APFPaper1.Perturbation
