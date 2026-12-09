/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_AScoreCarriedFromAJointToFourComplexNumbersByItsTableOnTheirEightRealPartsAndTheShareItGivesAnEffectOfTheJointOnAMixture
title: A score carried from a joint to four complex numbers by its table on their eight real parts, and the
 share it gives an effect of the joint on a mixture
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 16:13 Pacific: "proceed", to this seat's line "Next I type L6's clean closing
 theorem and try L7's row." L7 of this seat's page MISSING_LINKS, version 1. This seat's hinge of 2026-11-27
 (APFSib.Score: coords8, form8, a table G on a joint's eight coordinates). The joint as four complex numbers
 (APFSib.Place.toC). The two joint fragments' weights (jointWeight, jointWeightH), whose shape items 3 and 4
 copy.
status: DEFINITIONS. A way of carrying a score is chosen here. It is not derived.
statement: in words.
 1. (parts8) The eight real parts of four complex numbers, in the order of a joint's eight coordinates: the
    first way's first number's two parts, its second's, then the second way's.
 2. (scoreC) A table G on eight coordinates, read on the eight real parts of two fours of complex numbers. On
    two joints it is the hinge's form8 (a theorem, not said here).
 3. (scoreShare) The share a table G gives an effect of the joint on a mixture of joints, with meetings read:
    for each joint of the mixture, the score of what each carriers' map leaves on the yes leaves, added, over
    the score of the joint with itself, weighed by the joint's share in the mixture. It is jointWeight with G's
    score in place of the squared size above and in place of the joint's weight below.
 4. (scoreShareH) The same with meetings held or read. It is jointWeightH so changed.
note: What a carriers' map leaves is four complex numbers whose parts need not be whole. The hinge's table is
 said of joints, whose parts are whole. Item 2 carries the table to all fours of complex numbers by reading the
 same table on real parts. That is the choice made here. It is bilinear over the real numbers and it agrees
 with the table on joints. That no other bilinear carrying does so is a remark and is not typed. Where a joint
 scores nought with itself the share is nought by the convention for division. Nothing here says a share is a probability. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldOfTwoCarriersAndTwoHelpersTreesOnTheJointWithLeavesReadYesOrLabelledTheirMatricesAndTheWorldsWeight
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldWhoseMeetingsAreHeldOrReadTreesOnTheJointWithLeavesReadYesOrLabelledAndTheWorldsWeight

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFragH

namespace APFSib.ScoreShare

/-- 1. The eight real parts of four complex numbers, in the order of a joint's eight coordinates. -/
def parts8 (u : Fin 2 × Fin 2 → ℂ) : Fin 8 → ℝ :=
  ![(u (0, 0)).re, (u (0, 0)).im, (u (0, 1)).re, (u (0, 1)).im,
    (u (1, 0)).re, (u (1, 0)).im, (u (1, 1)).re, (u (1, 1)).im]

/-- 2. A table on eight coordinates, read on the eight real parts of two fours of complex numbers. -/
def scoreC (G : Fin 8 → Fin 8 → ℝ) (u v : Fin 2 × Fin 2 → ℂ) : ℝ :=
  APFPaper5.K1.tableForm G (parts8 u) (parts8 v)

variable {S : Type} {A : S → Type}

/-- 3. The share a table gives an effect of the joint on a mixture of joints, with meetings read. -/
noncomputable def scoreShare (G : Fin 8 → Fin 8 → ℝ) {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}
    {s0 : Fin 4 → S} (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    ((∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        scoreC G (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)
          (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) else 0) /
      APFSib.Score.form8 G (σ.2.1 i).2 (σ.2.1 i).2)

/-- 4. The share a table gives an effect of the joint on a mixture of joints, with meetings held or read. -/
noncomputable def scoreShareH (G : Fin 8 → Fin 8 → ℝ) {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}
    {s0 : Fin 4 → S} (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    ((∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        scoreC G (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)
          (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) else 0) /
      APFSib.Score.form8 G (σ.2.1 i).2 (σ.2.1 i).2)

end APFSib.ScoreShare
