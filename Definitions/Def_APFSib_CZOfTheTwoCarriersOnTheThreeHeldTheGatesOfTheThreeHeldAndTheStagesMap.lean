/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_CZOfTheTwoCarriersOnTheThreeHeldTheGatesOfTheThreeHeldAndTheStagesMap
title: CZ of the two carriers on the three held, the gates of the three held, and the stage's map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 12:52 Pacific: "proceed", to this seat's line on piece a of the plan for item 7.
 The builder's Defs of pass 326 (W8, czR, steer) and pass 307 (Xm).
status: DEFINITIONS.
statement: in words. The three held are the two carriers and the register.
 1. (czC) CZ of the two carriers on the three held: minus one where both carriers are at their second sides,
    one elsewhere.
 2. (heldGates) The gates of the three held: every unitary on carrier 0, every unitary on carrier 1 and every
    unitary on the register, each beside one on the other two; CZ of the register with each carrier; and czC.
 3. (stageMap θ b Y) The stage's map: Y on the carriers beside one on the register; then the exchange of the
    register's two sides where b is the second corner, and nothing where it is the first; then the steered
    turn of θ.
note: Nothing here says these are unitary or approached. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheSteeredTurnOfTheRegisterItsGatesCZOfTheRegisterWithEachCarrierAndTurnsOfTheRegisterItsBlocksAndTheRegisterPreparedAndRead
import Definitions.Def_APFOne_TwoCarriersTheControlledTurnTheExchangeOnTheSecondControlledByTheFirstTheTwoLevelTurnsAndTheGatesOfLocalTurnsAndTheExchange

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer

namespace APFSib.HeldGates

/-- 1. CZ of the two carriers, on the three held. -/
def czC : Matrix W8 W8 ℂ :=
  Matrix.diagonal fun x => if x.1.1 = 1 ∧ x.1.2 = 1 then -1 else 1

/-- 2. The gates of the three held. -/
def heldGates : Set (Matrix W8 W8 ℂ) :=
  {g | (∃ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
        g = APFTarget.kron (APFTarget.kron V (1 : Matrix (Fin 2) (Fin 2) ℂ)) (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
      (∃ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
        g = APFTarget.kron (APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) V) (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨
      (∃ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧
        g = APFTarget.kron (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) V) ∨
      g = czR 0 ∨ g = czR 1 ∨ g = czC}

/-- 3. The stage's map. The rightmost acts first. -/
noncomputable def stageMap (θ : Fin 2 × Fin 2 → ℝ) (b : Fin 2)
    (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix W8 W8 ℂ :=
  steer θ *
    APFTarget.kron (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else APFOne.Universal.Xm) *
    APFTarget.kron Y (1 : Matrix (Fin 2) (Fin 2) ℂ)

end APFSib.HeldGates
