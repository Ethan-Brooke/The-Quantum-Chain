/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheTurnsOfTheTwoNumbersOverAListOfRoundsTheProductsOfTheRoundsTurns
title: The turns of the two numbers over a list of rounds: the products of the rounds' turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:54 Pacific: "proceed", to this seat's line on the repeated round with the turns
 of all its rounds named. Row 242's Def (tagTurnU, tagTurnV).
status: DEFINITIONS.
statement: in words.
 1. (listTurnU) The turn of the first number over a list of what rounds' ends were told: the product, side by
    side, of the rounds' tagTurnU.
 2. (listTurnV) The same for the second number, with tagTurnV.
note: Nothing here says the turns are of size one. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheRoundThatTellsTheHelpersMapWithItsPathsAndTheTurnsOfTheTwoNumbersAsFunctionsOfWhatAnEndIsTold

set_option autoImplicit false

open Matrix APFSib.OneTry APFSib.TellRound

namespace APFSib.TellRepeat

/-- 1. The turn of the first number over a list of rounds. -/
noncomputable def listTurnU (l : List (Option (Matrix (Fin 2) (Fin 2) ℂ) × TryTag)) (a : Fin 2) : ℂ :=
  (l.map fun t => tagTurnU t a).prod

/-- 2. The turn of the second number over a list of rounds. -/
noncomputable def listTurnV (l : List (Option (Matrix (Fin 2) (Fin 2) ℂ) × TryTag)) (a : Fin 2) : ℂ :=
  (l.map fun t => tagTurnV t a).prod

end APFSib.TellRepeat
