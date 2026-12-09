/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_TurnRound
title: The rearrangement that turns a finite region round one place, turning over the one distinction that comes round
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_PairParity (holdStep). The map is a rearrangement with one
 turn-over, so it is of the kind the two readings of a hold adopted on 2026-11-14 11:33 HST
 (RULING_hold_readings_2026-11-14) allow. Paper 5 Supplement v7.33:3559-3564 and 3670-3674 (finite calibration
 certifies only a declared finite-resolution orbit cover) is the statement it is a count-model instance of.
 FOUNDATION_INPUTS is not consumed.
standing: a definition of a map. It is supplied, not derived, and no claim is made here that it is an
 admitted hold of any interface.
contents: turnRound m acts on the records of a region with m + 1 distinctions, numbered 0 to m. Each
 distinction below m comes to read what the next one read. Distinction m comes to read what distinction 0
 read, turned over. On two distinctions (m = 1) it is the quarter turn of the pair.
-/
import Definitions.Def_APFPaper5_K1_PairParity
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false
namespace APFPaper5.K1

/-- Turn the region round one place, turning over the one distinction that comes round. -/
def turnRound (m : ℕ) : (Fin (m + 1) → Bool) → Fin (m + 1) → Bool :=
  holdStep (fun j => decide (j.val = m)) (finRotate (m + 1))

end APFPaper5.K1
