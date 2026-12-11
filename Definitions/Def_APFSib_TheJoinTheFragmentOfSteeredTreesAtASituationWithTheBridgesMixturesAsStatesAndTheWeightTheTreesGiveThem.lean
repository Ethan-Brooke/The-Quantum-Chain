/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheJoinTheFragmentOfSteeredTreesAtASituationWithTheBridgesMixturesAsStatesAndTheWeightTheTreesGiveThem
title: The join, its words. For any available instruments of the fragment and a situation s0, Paper 5's fragment whose
 states are the bridge's mixtures of a carrier's numbers, whose effects are the steered trees at s0, whose measurements
 are those trees read yes or no, and whose weight of a tree on a mixture is the weight the tree gives each number,
 scaled by the number's own weight and mixed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:09 Pacific: "Proceed". This seat's MSG_235 (11:51), offering to draw
 the join. The far end (APFTarget.Fragment, SoundRep, KSaturationClosure); the bridge's mixtures and their matrices
 (APFBridge.Mix, vec, rhoOf, row 112), whose world weight this weight follows: each number's weight scaled by the
 number's own weight, and mixed. This seat's fragment (APFSib.Fragment: Inst, Tree, eff) and its answers exchanged and
 weights (compl, treeWeight).
status: SUPPLIED definitions. No world is named: the instruments are a parameter. Which instruments the one world makes
 available, under the condition of 09:50 and the starts of call 69, is the join's other half.
statement: in words.
 1. mixWeight s0 σ t: for the mixture σ, the sum over its numbers of the number's rational weight times the weight the
    tree t gives the number's two parts, divided by the number's own weight.
 2. treeFragment A sem s0: the fragment with the bridge's mixtures as states, the trees at s0 as effects and as
    measurements, each measurement's outcomes yes and no, the effect of yes the tree and of no the tree with its
    answers exchanged, and mixWeight as the weight.
note: When the instruments' operators are the world's branch maps divided by the square root of each instrument's total
 weight, mixWeight is the world's weight. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentsTreesWithTheirAnswersExchangedAndTheWeightATreeGivesACarriersNumber
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Fragment

namespace APFSib.Join

/-- 1. The weight of a tree on a mixture. -/
noncomputable def mixWeight {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {s0 : S} (σ : APFBridge.Mix)
    (t : Tree A sem s0) : ℝ :=
  ∑ k, ((σ.2.1 k).1 : ℝ) * (treeWeight t (APFBridge.vec (σ.2.1 k).2) / (APFPaper6.TurnRule3.weight (σ.2.1 k).2 : ℝ))

/-- 2. The fragment of steered trees at a situation. -/
noncomputable def treeFragment {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) (s0 : S) : APFTarget.Fragment where
  St := APFBridge.Mix
  Ef := Tree A sem s0
  Ms := Tree A sem s0
  Out := fun _ => Bool
  outFin := fun _ => inferInstance
  effectOf := fun t b => if b then t else compl t
  weight := mixWeight

end APFSib.Join
