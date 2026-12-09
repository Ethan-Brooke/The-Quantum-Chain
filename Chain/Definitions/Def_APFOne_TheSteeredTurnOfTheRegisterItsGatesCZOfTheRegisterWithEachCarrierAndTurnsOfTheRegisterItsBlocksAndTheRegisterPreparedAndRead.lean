/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 326, 2026-12-01; not gated, not reviewed)
name: APFOne_TheSteeredTurnOfTheRegisterItsGatesCZOfTheRegisterWithEachCarrierAndTurnsOfTheRegisterItsBlocksAndTheRegisterPreparedAndRead
title: The steered turn of the register: its gates, CZ of the register with each carrier and turns of the register;
 its blocks; and the register prepared and read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 08:53 Pacific: "Proceed". Sib's scoping NOTE of 2026-11-30 21:11,
 section 3 ("a steered turn of r: four of these gates, between r and each carrier in turn, with a turn of r between
 them, turn r by an angle chosen by the carriers' corner: any four angles"; "a two-outcome instrument with any
 diagonal pair") and item 6 of its table. Pass 324's Def (W8: the carriers' corners beside the register's).
status: DEFINITIONS.
statement: in words. W8 is the three held: the carriers' corner p and the register's side c.
 1. (carrierSide) The side of carrier i at a corner of the three held.
 2. (czR) CZ of the register with carrier i: minus one where both are at their second sides, one elsewhere.
 3. (ryM) The real turn by the angle φ on one number: (cos φ, −sin φ; sin φ, cos φ).
 4. (regTurn) The turn ryM φ on the register, 1 on the carriers.
 5. (blk, steer) The map on the three held that is f p on the register at each corner p of the carriers; the
    steered turn, ryM (θ p) at each corner p.
 6. (sg, steerAngle) The sign of a side, and the angle δ + ±α + ±γ + ±β that the circuit gives at a corner.
 7. (angA, angB, angG, angD) The four angles that give the target angles θ: a quarter of their sums and differences.
 8. (steerCirc) The circuit: turns of the register by δ, γ, β, α, with CZ of the register with carrier 1, carrier
    0, carrier 1, carrier 0 after each, in that order.
 9. (steerGates) The gates: the two CZs and every turn of the register.
 10. (prepReg, readReg) The register set to its first side beside the carriers; the register read at side r.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Definitions.Def_APFOne_AnySplitOfTheFourNumbersIntoTheHeldAndTheHelpersItsProductMapsChannelFromAnyStartOfTheHelpersProductLeavesNearnessAndTheSplitThreeAndOne

set_option autoImplicit false

open Matrix APFOne.Split

namespace APFOne.Steer

/-- 1. The side of carrier `i` at a corner of the three held. -/
def carrierSide (i : Fin 2) (x : W8) : Fin 2 := if i = 0 then x.1.1 else x.1.2

/-- 2. CZ of the register with carrier `i`. -/
def czR (i : Fin 2) : Matrix W8 W8 ℂ :=
  Matrix.diagonal fun x => if carrierSide i x = 1 ∧ x.2 = 1 then -1 else 1

/-- 3. The real turn by `φ` on one number. -/
noncomputable def ryM (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos φ : ℝ) : ℂ), -((Real.sin φ : ℝ) : ℂ); ((Real.sin φ : ℝ) : ℂ), ((Real.cos φ : ℝ) : ℂ)]

/-- 4. The turn `ryM φ` on the register. -/
noncomputable def regTurn (φ : ℝ) : Matrix W8 W8 ℂ :=
  APFTarget.kron (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ryM φ)

/-- 5. The map that is `f p` on the register at each corner `p` of the carriers. -/
def blk (f : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix W8 W8 ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then f x.1 x.2 y.2 else 0

/-- 5. The steered turn: `ryM (θ p)` on the register at each corner `p`. -/
noncomputable def steer (θ : Fin 2 × Fin 2 → ℝ) : Matrix W8 W8 ℂ := blk fun p => ryM (θ p)

/-- 6. The sign of a side. -/
def sg (x : Fin 2) : ℝ := if x = 0 then 1 else -1

/-- 6. The angle the circuit gives at the corner `p`. -/
def steerAngle (α β γ δ : ℝ) (p : Fin 2 × Fin 2) : ℝ := δ + sg p.1 * α + sg p.2 * γ + sg p.1 * sg p.2 * β

/-- 7. The four angles that give the target angles `θ`. -/
noncomputable def angA (θ : Fin 2 × Fin 2 → ℝ) : ℝ := (θ (0, 0) - θ (1, 0) + θ (0, 1) - θ (1, 1)) / 4

noncomputable def angB (θ : Fin 2 × Fin 2 → ℝ) : ℝ := (θ (0, 0) - θ (1, 0) - θ (0, 1) + θ (1, 1)) / 4

noncomputable def angG (θ : Fin 2 × Fin 2 → ℝ) : ℝ := (θ (0, 0) + θ (1, 0) - θ (0, 1) - θ (1, 1)) / 4

noncomputable def angD (θ : Fin 2 × Fin 2 → ℝ) : ℝ := (θ (0, 0) + θ (1, 0) + θ (0, 1) + θ (1, 1)) / 4

/-- 8. The circuit. The rightmost acts first. -/
noncomputable def steerCirc (α β γ δ : ℝ) : Matrix W8 W8 ℂ :=
  czR 0 * regTurn α * czR 1 * regTurn β * czR 0 * regTurn γ * czR 1 * regTurn δ

/-- 9. The gates. -/
def steerGates : Set (Matrix W8 W8 ℂ) := {g | g = czR 0 ∨ g = czR 1 ∨ ∃ φ : ℝ, g = regTurn φ}

/-- 10. The register set to its first side beside the carriers. -/
def prepReg : Matrix W8 (Fin 2 × Fin 2) ℂ := Matrix.of fun x p => if x.1 = p ∧ x.2 = 0 then 1 else 0

/-- 10. The register read at side `r`. -/
def readReg (r : Fin 2) : Matrix (Fin 2 × Fin 2) W8 ℂ := Matrix.of fun p x => if x.1 = p ∧ x.2 = r then 1 else 0

end APFOne.Steer
