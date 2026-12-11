/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper1_Perturbation
title: Perturbations, threat sets, separable and irreducibly joint pairs, and margins
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Author direction 2026-11-12 ("The true void that separates them is where the perturbations are"; "Go"
 on putting perturbations on the ledger as definitions). B05 r2 header: a context includes its fixed
 resolution, perturbations and duration. Reference - IJC Dichotomy Theorem and the Quantum-Interface Bridge
 (2026-04-26) sections 1.1-1.2 (threat class, joint threat class, the two branches). Paper 1 Supplement
 v9.28:1710-1723 (a stability margin for discriminators).
status_of_the_data: `breaks`, `breaksPair` and `strength` are SUPPLIED relations and a supplied function on a
 perturbation type. No law on them is assumed in this module. No declared input mentions them. Whether
 FOUNDATION_INPUTS should say that a context carries them is the author's decision.
statement: threatSet breaks d is the set of perturbations that break d. Separable says every perturbation that
 breaks the pair breaks one of its members; IrreduciblyJoint says some perturbation breaks the pair and
 neither member. MemberThreatsCount says a perturbation that breaks a member breaks the pair. margin and
 pairMargin are the infimal strengths of the perturbations that break a distinction, respectively a pair.
-/
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false
namespace APFPaper1.Perturbation

universe uD uT
variable {D : Type uD} {T : Type uT}

/-- The perturbations that break `d`. -/
def threatSet (breaks : T → D → Prop) (d : D) : Set T := {t | breaks t d}

/-- Every perturbation that breaks the pair breaks one of its members. -/
def Separable (breaks : T → D → Prop) (breaksPair : T → D → D → Prop) (d1 d2 : D) : Prop :=
  ∀ t, breaksPair t d1 d2 → breaks t d1 ∨ breaks t d2

/-- Some perturbation breaks the pair and neither member. -/
def IrreduciblyJoint (breaks : T → D → Prop) (breaksPair : T → D → D → Prop) (d1 d2 : D) : Prop :=
  ∃ t, breaksPair t d1 d2 ∧ ¬ breaks t d1 ∧ ¬ breaks t d2

/-- A perturbation that breaks a member breaks the pair. -/
def MemberThreatsCount (breaks : T → D → Prop) (breaksPair : T → D → D → Prop) (d1 d2 : D) : Prop :=
  ∀ t, breaks t d1 ∨ breaks t d2 → breaksPair t d1 d2

/-- The infimal strength of the perturbations that break `d`. -/
noncomputable def margin (strength : T → NNReal) (breaks : T → D → Prop) (d : D) : ℝ :=
  sInf {s : ℝ | ∃ t, breaks t d ∧ (strength t : ℝ) = s}

/-- The infimal strength of the perturbations that break the pair. -/
noncomputable def pairMargin (strength : T → NNReal) (breaksPair : T → D → D → Prop)
    (d1 d2 : D) : ℝ :=
  sInf {s : ℝ | ∃ t, breaksPair t d1 d2 ∧ (strength t : ℝ) = s}

end APFPaper1.Perturbation
