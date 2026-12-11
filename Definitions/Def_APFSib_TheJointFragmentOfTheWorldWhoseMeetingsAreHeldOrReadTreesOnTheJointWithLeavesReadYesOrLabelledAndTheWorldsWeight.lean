/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheJointFragmentOfTheWorldWhoseMeetingsAreHeldOrReadTreesOnTheJointWithLeavesReadYesOrLabelledAndTheWorldsWeight
title: The joint fragment of the world whose meetings are held or read: trees on the joint with leaves read yes or
 labelled, and the world's weight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54); 17:30: "OK, good proceed. Let's
 get after it goes as far as you can." This seat's world whose meetings are held or read (APFSib.HoldWorld) and its
 joint fragment of row 185's world (APFSib.JointFrag, row 189), whose files stay as filed.
status: DEFINITIONS. Row 189's definitions, for the world whose meetings are held or read.
statement:
 1. carrierK4H: the carriers' map along a leaf and a last corner of the helpers.
 2. jointEffOpH: an effect of the joint, a tree with a set of leaves read yes; its matrix.
 3. jointWeightH: the world's weight of such an effect on a mixture of joints.
 4. jointFragmentH: states the joint bridge's mixtures; effects trees with yes sets; measurements trees with each leaf
    labelled by one of k outcomes; the world's weight.
 5. jointProcsH: the trees acting on mixtures of joints through their carriers' maps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingHeldTheParityQuarterTurnOnTwoNumbersCornersAndTheWorldOfTwoCarriersAndTwoHelpersWhoseMeetingsAreHeldOrRead
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldOfTwoCarriersAndTwoHelpersTreesOnTheJointWithLeavesReadYesOrLabelledTheirMatricesAndTheWorldsWeight

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld

namespace APFSib.JointFragH

variable {S : Type} {A : S → Type}

/-- 1. The carriers' map of a tree of the world whose meetings are held or read, along a leaf and a last corner of
the helpers: the helpers at both sides, the tree run, the helpers read there and forgotten. -/
noncomputable def carrierK4H {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s) (q : Fin (leafNM t) × (Fin 2 × Fin 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  readOut q.2 * leafKM t q.1 * helpersIn

/-- 2. The matrix of an effect of the joint: the sum, over the yes leaves and every last corner of the helpers, of
each carriers' map's adjoint times itself. -/
noncomputable def jointEffOpH {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S}
    (t : TreeM (JAct4H A meets) (jsem4H sem meets) s0) (yes : Fin (leafNM t) → Bool) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2), if yes q.1 then (carrierK4H t q)ᴴ * carrierK4H t q else 0

/-- 3. The world's weight of an effect of the joint on a mixture of joints, as row 189's. -/
noncomputable def jointWeightH {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {s0 : Fin 4 → S} (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    ((∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        ∑ c, Complex.normSq ((carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2) c) else 0) /
      (jweight (σ.2.1 i).2 : ℝ))

/-- 4. The joint fragment of the world whose meetings are held or read, at `s0`. -/
noncomputable def jointFragmentH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) :
    APFTarget.Fragment where
  St := JMix
  Ef := Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)
  Ms := Σ k : ℕ, Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Fin k)
  Out := fun m => Fin m.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => ⟨m.2.1, fun l => decide (m.2.2 l = o)⟩
  weight := jointWeightH

/-- 5. The processes of the joint fragment: the trees from `s0`, each acting on a mixture of joints through its
carriers' maps. -/
noncomputable def jointProcsH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (s0 : Fin 4 → S) :
    APFTarget.Processes (jointFragmentH sem meets s0) where
  Pr := TreeM (JAct4H A meets) (jsem4H sem meets) s0
  act := fun t σ => APFSib.ResJoint.kmixAct (carrierKH t) σ

end APFSib.JointFragH
