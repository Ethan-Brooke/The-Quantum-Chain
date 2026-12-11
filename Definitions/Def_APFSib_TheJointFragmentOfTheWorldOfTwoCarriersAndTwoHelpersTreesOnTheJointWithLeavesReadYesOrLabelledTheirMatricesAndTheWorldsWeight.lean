/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheJointFragmentOfTheWorldOfTwoCarriersAndTwoHelpersTreesOnTheJointWithLeavesReadYesOrLabelledTheirMatricesAndTheWorldsWeight
title: The joint fragment of the world of two carriers and two helpers: trees on the joint with leaves read yes or
 labelled, their matrices, the world's weight, and the processes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 11:48 Pacific: "computer is back, proceed", to this seat's plan of 11:09 (step 1: the
 joint fragment). The ruling of 2026-11-30 06:45: a process includes a steered tree of the world's instruments. Row
 185's world of two carriers and two helpers; the joint bridge's mixtures.
status: DEFINITIONS.
statement:
 1. jointEffOp: an effect of the joint, a tree with a set of leaves read yes; its matrix, the sum over the yes leaves
    and the helpers' last corners of each carriers' map's adjoint times itself.
 2. jointWeight: the world's weight of such an effect on a mixture of joints: each joint run through the tree, the
    squared sizes of what each carriers' map leaves on the yes leaves added, over the joint's weight, weighed by its
    share.
 3. jointFragment: states the joint bridge's mixtures; effects trees with yes sets; measurements trees with each leaf
    labelled by one of k outcomes; the world's weight.
 4. jointProcs: the trees acting on mixtures of joints through their carriers' maps.
note: The weight squares what is left, as the pair fragment's weight does (row 176). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTheTwoCarriersInTheWorldOfTwoCarriersAndTwoHelpersItsCarriersMapsInRowAFamilyOfMapsActingOnMixturesOfJointsAndItsProcesses

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge

namespace APFSib.JointFrag

variable {S : Type} {A : S → Type}

/-- 1. The matrix of an effect of the joint: a tree of the world of two carriers and two helpers with a set of its
leaves read yes; the sum, over the yes leaves and every last corner of the helpers, of each carriers' map's adjoint
times itself. -/
noncomputable def jointEffOp {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}
    (t : TreeM (JAct4 A meets) (jsem4 sem meets) s0) (yes : Fin (leafNM t) → Bool) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), if yes q.1 then (carrierK4 t q)ᴴ * carrierK4 t q else 0

/-- 2. The world's weight of an effect of the joint on a mixture of joints: each joint run through the tree, the
squared sizes of what each carriers' map leaves on the yes leaves added, over the joint's own weight, weighed by its
share in the mixture. -/
noncomputable def jointWeight {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S} (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    ((∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        ∑ c, Complex.normSq ((carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) c) else 0) /
      (jweight (σ.2.1 i).2 : ℝ))

/-- 3. The joint fragment of the world of two carriers and two helpers at `s0`: the joint bridge's mixtures as
states; trees on the joint with a set of leaves read yes as effects; trees on the joint with each leaf labelled by
one of `k` outcomes as measurements; and the world's weight. -/
noncomputable def jointFragment (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) :
    APFTarget.Fragment where
  St := JMix
  Ef := Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)
  Ms := Σ k : ℕ, Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Fin k)
  Out := fun m => Fin m.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => ⟨m.2.1, fun l => decide (m.2.2 l = o)⟩
  weight := jointWeight

/-- 4. The processes of the joint fragment: the trees from `s0`, each acting on a mixture of joints through its
carriers' maps, as `resProcs` does. -/
noncomputable def jointProcs (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) :
    APFTarget.Processes (jointFragment sem meets s0) where
  Pr := TreeM (JAct4 A meets) (jsem4 sem meets) s0
  act := fun t σ => APFSib.ResJoint.kmixAct (APFSib.ResJoint.carrierKF t) σ

end APFSib.JointFrag
