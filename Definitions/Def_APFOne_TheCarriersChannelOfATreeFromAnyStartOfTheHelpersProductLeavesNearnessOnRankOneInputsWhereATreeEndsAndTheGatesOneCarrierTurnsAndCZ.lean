/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 311, 2026-11-30; not gated, not reviewed)
name: APFOne_TheCarriersChannelOfATreeFromAnyStartOfTheHelpersProductLeavesNearnessOnRankOneInputsWhereATreeEndsAndTheGatesOneCarrierTurnsAndCZ
title: The carriers' channel of a tree on the four numbers from any start of the helpers; product leaves; nearness
 to a turn on rank-one inputs from every start; where a tree's leaves end; and the gates, one-carrier turns and CZ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 11:24 Pacific: "proceed". Sib's MSG_292 (11:09): universality on
 rank four in KProcessUnitary's form, a tree whose carriers' channel is near Q · Qᴴ on every matrix unit. This seat's
 MSG_295 (12:00): the chaining's form. Sib's resource world (APFSib.MTree, APFSib.ResWorld: TreeM, leafKM, leafEndM,
 resIn, readOut, czM, W4) and her retries' startWeight (APFSib.ResRetry).
status: DEFINITIONS.
statement: in words.
 1. (chanW) The carriers' channel of a tree from the helpers' start w: the sum, over its leaves and the helpers' last
    corners, of each carriers' map times the input times its adjoint. From w a half everywhere it is the carriers'
    channel of Sib's carrierK4.
 2. (ProductLeaves) Every leaf's map is a map on the carriers beside a map on the helpers.
 3. (NearR) Near a turn g on rank-one inputs from every start of the helpers, with δ.
 4. (EndsIn) Every leaf ends where a condition holds.
 5. (chainGates) The gates: V on the first carrier, V on the second, V unitary; and CZ.
 6. (hadU) The unitary Hadamard turn.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry

namespace APFOne.Chain

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

/-- 1. The carriers' channel of a tree of instruments on the four numbers, from the helpers' start `w`: over
its leaves and the helpers' last corners, each carriers' map times the input times its adjoint. -/
noncomputable def chanW {s : J} (t : TreeM Bt isem s) (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) : M4 :=
  ∑ q : Fin (leafNM t) × (Fin 2 × Fin 2),
    (readOut q.2 * leafKM t q.1 * resIn w) * ρ * (readOut q.2 * leafKM t q.1 * resIn w)ᴴ

/-- 2. Every leaf's map is a product: a map on the carriers beside a map on the helpers. -/
def ProductLeaves {s : J} (t : TreeM Bt isem s) : Prop :=
  ∀ l, ∃ A Bm : M4, leafKM t l = APFTarget.kron A Bm

/-- 3. Near the turn `g` on rank-one inputs from every start of the helpers: on every v vᴴ, each entry of the
carriers' channel from `w` is at most δ times the two weights from the start's weight times g v vᴴ gᴴ. -/
def NearR (δ : ℝ) {s : J} (t : TreeM Bt isem s) (g : M4) : Prop :=
  ∀ (w v : Fin 2 × Fin 2 → ℂ) (i j : Fin 2 × Fin 2),
    ‖(chanW t w (vecMulVec v (star v)) - ((startWeight w : ℝ) : ℂ) • (g * vecMulVec v (star v) * gᴴ)) i j‖ ≤
      δ * startWeight w * startWeight v

/-- 4. Every leaf of the tree ends at a situation where `Inv` holds. -/
def EndsIn (Inv : J → Prop) {s : J} (t : TreeM Bt isem s) : Prop :=
  ∀ l, Inv (leafEndM t l)

/-- 5. The gates: a one-carrier unitary on the first carrier, a one-carrier unitary on the second, and CZ. -/
def chainGates : Set M4 :=
  {g | (∃ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧ g = APFTarget.kron V 1) ∨
    (∃ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧ g = APFTarget.kron 1 V) ∨ g = czM}

/-- 6. The unitary Hadamard turn. -/
noncomputable def hadU : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, 1; 1, -1]

end APFOne.Chain
