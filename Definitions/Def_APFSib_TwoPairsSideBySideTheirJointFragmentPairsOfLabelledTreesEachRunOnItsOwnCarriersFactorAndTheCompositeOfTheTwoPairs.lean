/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TwoPairsSideBySideTheirJointFragmentPairsOfLabelledTreesEachRunOnItsOwnCarriersFactorAndTheCompositeOfTheTwoPairs
title: Two pairs side by side, each a carrier with its own partner: their joint fragment, whose measurements are pairs
 of labelled trees each run on its own carrier's factor, and the composite of the two pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 07:09 Pacific: "Consult the physics - answer is obvious", on this
 seat's three readings for item (v) on the closure fragment (NOTE of 06:56). Read here as: every carrier brings its own
 partner, so a composite is two pairs side by side. The author's ruling of 2026-11-19 (two ways meet only when they
 arrive at the same place with the same heading), read here as: two pairs that do not meet run each on its own
 carrier's factor. The joint bridge's mixtures, joint numbers and product of mixtures (this seat's row 116).
status: DEFINITIONS. A SUPPLIED composite: that the two pairs never meet is the reading named above, not a theorem.
statement:
 1. onFirst, onSecond: a matrix on one carrier acting on the first, or the second, carrier's factor of the joint.
 2. weight2: the weight a tree of the second pair gives a joint vector, its branch maps acting on the second
    carrier's factor.
 3. weight12: the weight a pair of trees gives a joint vector, the first pair's tree run on the first carrier's
    factor and then the second pair's on the second.
 4. pairWeight: the world's weight of a pair of trees on a mixture of joints of the two carriers.
 5. pairFragment: the joint fragment of two pairs. Its states are the joint bridge's mixtures of joints; its effects
    are pairs of trees, one of each pair; its measurements are pairs of labelled trees, with the pairs of their
    outcomes.
 6. twoPairs: the composite whose parts are the two pairs' fragments of labelled trees, with the joint fragment,
    the joint bridge's product of mixtures, and the pair of two effects.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentsLabelledTreesEachLeafAnOutcomeOutOfKTheYesNoTreeOfAnOutcomeAndTheFragmentWhoseMeasurementsTheyAre
import Definitions.Def_APFSib_TwoWaysAtAPlaceAsPaper5sJointFragmentMixturesOfJointsHeldThereAndPairsOfWordsReadAtEveryPairOfPlacesAndSides

set_option autoImplicit false

open Matrix APFSib.Fragment APFSib.Measure APFSib.Steering

namespace APFSib.TwoPairs

/-- 1. A matrix on one carrier, acting on the first carrier's factor of the joint. -/
noncomputable def onFirst (K : M2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := APFTarget.kron K 1

/-- 1. A matrix on one carrier, acting on the second carrier's factor of the joint. -/
noncomputable def onSecond (K : M2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := APFTarget.kron 1 K

/-- 2. The weight a tree of the second pair gives a joint vector of the two carriers: its branch maps act on the
second carrier's factor. -/
noncomputable def weight2 {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} :
    {s : S} → Tree A sem s → (Fin 2 × Fin 2 → ℂ) → ℝ
  | _, .yes _, X => ∑ c, Complex.normSq (X c)
  | _, .no _, _ => 0
  | _, .step s a child, X => ∑ j, weight2 (child j) (onSecond ((sem s a).K j) *ᵥ X)

/-- 3. The weight a pair of trees gives a joint vector: the first pair's tree run on the first carrier's factor, then
the second pair's tree on the second. -/
noncomputable def weight12 {S1 S2 : Type} {A1 : S1 → Type} {A2 : S2 → Type} {sem1 : ∀ s, A1 s → Inst S1}
    {sem2 : ∀ s, A2 s → Inst S2} {s2 : S2} (t2 : Tree A2 sem2 s2) :
    {s : S1} → Tree A1 sem1 s → (Fin 2 × Fin 2 → ℂ) → ℝ
  | _, .yes _, X => weight2 t2 X
  | _, .no _, _ => 0
  | _, .step s a child, X => ∑ j, weight12 t2 (child j) (onFirst ((sem1 s a).K j) *ᵥ X)

/-- 4. The world's weight of a pair of trees on a mixture of joints of the two carriers. -/
noncomputable def pairWeight {S1 S2 : Type} {A1 : S1 → Type} {A2 : S2 → Type} {sem1 : ∀ s, A1 s → Inst S1}
    {sem2 : ∀ s, A2 s → Inst S2} {s1 : S1} {s2 : S2} (σ : APFSib.JointBridge.JMix)
    (x : Tree A1 sem1 s1 × Tree A2 sem2 s2) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    (weight12 x.2 x.1 (APFSib.Place.toC (σ.2.1 i).2) / (APFSib.JointBridge.jweight (σ.2.1 i).2 : ℝ))

/-- 5. The joint fragment of two pairs: the joint bridge's mixtures as states, pairs of trees as effects, and pairs of
labelled trees as measurements, with the pairs of their outcomes. -/
noncomputable def pairFragment {S1 S2 : Type} (A1 : S1 → Type) (sem1 : ∀ s, A1 s → Inst S1) (s1 : S1)
    (A2 : S2 → Type) (sem2 : ∀ s, A2 s → Inst S2) (s2 : S2) : APFTarget.Fragment where
  St := APFSib.JointBridge.JMix
  Ef := Tree A1 sem1 s1 × Tree A2 sem2 s2
  Ms := (Σ k : ℕ, LTree A1 sem1 k s1) × (Σ k : ℕ, LTree A2 sem2 k s2)
  Out := fun m => Fin m.1.1 × Fin m.2.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => (yesAt o.1 m.1.2, yesAt o.2 m.2.2)
  weight := pairWeight

/-- 6. The composite of two pairs: each pair's fragment of labelled trees, the joint fragment, the joint bridge's
product of mixtures, and the pair of two effects. -/
noncomputable def twoPairs {S1 S2 : Type} (A1 : S1 → Type) (sem1 : ∀ s, A1 s → Inst S1) (s1 : S1)
    (A2 : S2 → Type) (sem2 : ∀ s, A2 s → Inst S2) (s2 : S2) : APFTarget.Composite where
  A := ltreeFragment A1 sem1 s1
  B := ltreeFragment A2 sem2 s2
  AB := pairFragment A1 sem1 s1 A2 sem2 s2
  pairSt := APFSib.JointBridge.pairSt
  pairEf := fun a b => (a, b)

end APFSib.TwoPairs
