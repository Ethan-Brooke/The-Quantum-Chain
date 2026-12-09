/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheJointOfTheTwoCarriersInTheWorldOfTwoCarriersAndTwoHelpersItsCarriersMapsInRowAFamilyOfMapsActingOnMixturesOfJointsAndItsProcesses
title: The joint of the two carriers in the world of two carriers and two helpers: its carriers' maps in row, a family
 of carriers' maps acting on mixtures of joints, and its processes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 11:02 Pacific: "proceed", to this seat's list of 10:52 (item 4: item (vi) on rank four
 in the world of four numbers with the meeting rule). This seat's world of two pairs with meetings (row 181), whose
 act on mixtures of joints this generalizes to any family of carriers' maps; its world of two carriers and two helpers
 (row 185).
status: DEFINITIONS.
statement:
 1. carrierKF: the carriers' maps of a tree, one for each leaf and each last corner of the helpers, in row.
 2. kmixQ, kmixU, kmixAct: a family of carriers' maps acting on a mixture of joints of the two carriers, joint by
    joint, as row 181's act does; where the total is nought the mixture is left as it is.
 3. resProcs: the processes of the two carriers' joint, measured at the carriers' situations: the trees from s0,
    each acting through its carriers' maps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ
import Definitions.Def_APFSib_TheWorldOfTwoPairsWithMeetingsThreeNumbersAndAFreeWayTheirInstrumentsProcessTreesAndTheirActOnTheCarriersWithTheHelperPreparedAndForgotten

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.MeetWorld APFSib.JointBridge

namespace APFSib.ResJoint

variable {S : Type} {A : S → Type}

/-- 1. The carriers' maps of a tree of the world of two carriers and two helpers, one for each leaf and each last
corner of the helpers, in row. -/
noncomputable def carrierKF {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s) (q : Fin (leafNM t * 4)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  carrierK4 t ((finProdFinEquiv.symm q).1, corners.symm (finProdFinEquiv.symm q).2)

/-- 2. The weight each joint of a mixture and each map of a family of carriers' maps are given, before the total is
taken out. -/
noncomputable def kmixQ {m : ℕ} (K : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (σ : JMix)
    (k : Fin (σ.1 * m)) : ℚ :=
  (σ.2.1 (finProdFinEquiv.symm k).1).1 *
    leafShareJ (K (finProdFinEquiv.symm k).2 *ᵥ APFSib.Place.toC (σ.2.1 (finProdFinEquiv.symm k).1).2)
      (σ.2.1 (finProdFinEquiv.symm k).1).2

/-- 2. The joint each joint of a mixture is sent to by each map of the family. -/
noncomputable def kmixU {m : ℕ} (K : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (σ : JMix)
    (k : Fin (σ.1 * m)) : APFPaper6.TwoWays.Joint2 :=
  leafNumJ (K (finProdFinEquiv.symm k).2 *ᵥ APFSib.Place.toC (σ.2.1 (finProdFinEquiv.symm k).1).2)

/-- 2. A family of carriers' maps acting on a mixture of joints of the two carriers, joint by joint, as row 181's
act does; where the total is nought the mixture is left as it is. -/
noncomputable def kmixAct {m : ℕ} (K : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (σ : JMix) : JMix :=
  if hT : 0 < ∑ k, kmixQ K σ k then
    ⟨σ.1 * m, fun k => (kmixQ K σ k / ∑ k, kmixQ K σ k, kmixU K σ k),
      ⟨fun k => ⟨div_nonneg (mul_nonneg (σ.2.2.1 _).1 (by
          unfold leafShareJ
          split_ifs with h
          · exact (Classical.choose_spec h).1
          · exact le_refl 0)) hT.le, by
          dsimp only
          unfold kmixU leafNumJ
          split_ifs with h
          · exact (Classical.choose_spec h).1
          · decide⟩,
        by
          dsimp only
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hT.ne'⟩⟩
  else σ

/-- 3. The processes of the two carriers' joint in the world of two carriers and two helpers, measured at the
carriers' situations at `s0`: the trees from `s0`, each acting joint by joint through its carriers' maps. -/
noncomputable def resProcs (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) :
    APFTarget.Processes (APFSib.TwoPairs.pairFragment A sem (s0 0) A sem (s0 1)) where
  Pr := TreeM (JAct4 A meets) (jsem4 sem meets) s0
  act := fun t σ => kmixAct (carrierKF t) σ

end APFSib.ResJoint
